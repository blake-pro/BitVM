use crate::wots::{Wots, Wots64, Wots96};
use bitvm::treepp::*;
use serde::{Deserialize, Serialize};

pub const INPUT_WIRE_NUM: usize = 508;
pub const LAMPORT_FRAGMENT_BYTES: usize = 16;
pub const LAMPORT_FRAGMENTS_PER_STACK_ITEM: usize = 2;
pub const PROVER_SIG_LEN: usize = INPUT_WIRE_NUM / LAMPORT_FRAGMENTS_PER_STACK_ITEM;
pub type OperatorAssertSecretKey = Vec<[[u8; 16]; 2]>;
pub type OperatorAssertPublicKey = Vec<[[u8; 20]; 4]>;

pub type Label = Vec<u8>;
pub type LabelHash = [u8; 20];
#[derive(Serialize, Deserialize, Eq, PartialEq, Clone)]
pub struct WireHash {
    pub true_label_hash: LabelHash,
    pub false_label_hash: LabelHash,
}

pub fn label_hash(label: &Label) -> LabelHash {
    use bitcoin::hashes::{hash160, Hash};
    hash160::Hash::hash(label).to_byte_array()
}

pub fn lamport_public_key(secret_key: &OperatorAssertSecretKey) -> OperatorAssertPublicKey {
    assert_eq!(secret_key.len(), INPUT_WIRE_NUM);
    secret_key
        .chunks_exact(LAMPORT_FRAGMENTS_PER_STACK_ITEM)
        .map(|pair| {
            std::array::from_fn(|selection| {
                let mut preimage = pair[0][selection & 1].to_vec();
                preimage.extend_from_slice(&pair[1][(selection >> 1) & 1]);
                label_hash(&preimage)
            })
        })
        .collect()
}

pub fn lamport_sign(secret_key: &OperatorAssertSecretKey, bits: &[bool]) -> Vec<Vec<u8>> {
    assert_eq!(secret_key.len(), INPUT_WIRE_NUM);
    assert_eq!(bits.len(), INPUT_WIRE_NUM);
    secret_key
        .chunks_exact(LAMPORT_FRAGMENTS_PER_STACK_ITEM)
        .zip(bits.chunks_exact(LAMPORT_FRAGMENTS_PER_STACK_ITEM))
        .map(|(pair, selected)| {
            let mut preimage = pair[0][usize::from(selected[0])].to_vec();
            preimage.extend_from_slice(&pair[1][usize::from(selected[1])]);
            preimage
        })
        .collect()
}

pub fn pack_lamport_fragments(fragments: &[[u8; 16]]) -> Vec<Vec<u8>> {
    assert_eq!(fragments.len(), INPUT_WIRE_NUM);
    fragments
        .chunks_exact(LAMPORT_FRAGMENTS_PER_STACK_ITEM)
        .map(|chunk| chunk.iter().flat_map(|fragment| fragment.iter().copied()).collect())
        .collect()
}

pub fn pack_labels_for_forward_read(labels: &[Label]) -> Vec<Vec<u8>> {
    assert_eq!(labels.len(), INPUT_WIRE_NUM);
    assert!(labels.iter().all(|label| label.len() == LAMPORT_FRAGMENT_BYTES));
    labels.iter().rev().cloned().collect()
}

fn label_hash_script() -> Script {
    script! {
        OP_HASH160
    }
}

pub fn wrongly_challenged_hashlock_script(hashlock: &LabelHash) -> Script {
    script! {
        { label_hash_script() }
        { hashlock.to_vec() }
        OP_EQUALVERIFY
        OP_TRUE
    }
}

pub fn wrongly_challenged_hashlocks_script(hashlocks: &[LabelHash]) -> Script {
    assert!(!hashlocks.is_empty(), "wrongly challenged script requires at least one hashlock");
    script! {
        for hashlock in hashlocks.iter().rev() {
            { label_hash_script() }
            { hashlock.to_vec() }
            OP_EQUALVERIFY
        }
        OP_TRUE
    }
}

pub fn wrongly_challenged_selected_hashlock_script(hashlocks: &[LabelHash]) -> Script {
    assert!(!hashlocks.is_empty(), "wrongly challenged script requires at least one hashlock");
    script! {
        for (index, hashlock) in hashlocks.iter().enumerate() {
            OP_DUP
            { index }
            OP_EQUAL
            OP_IF
                OP_DROP
                { wrongly_challenged_hashlock_script(hashlock) }
            OP_ELSE
        }
        OP_DROP
        OP_FALSE
        for _ in hashlocks {
            OP_ENDIF
        }
    }
}

pub fn verify_prover_assert_script_lamport(
    prover_lamport_pubkey: &OperatorAssertPublicKey,
) -> Script {
    assert_eq!(prover_lamport_pubkey.len(), INPUT_WIRE_NUM / LAMPORT_FRAGMENTS_PER_STACK_ITEM);
    script! {
        for group in prover_lamport_pubkey.iter().rev() {
            OP_DUP
            { label_hash_script() }
            { group[0].to_vec() }
            OP_EQUAL
            OP_TOALTSTACK
            OP_DUP
            { label_hash_script() }
            { group[1].to_vec() }
            OP_EQUAL
            OP_TOALTSTACK
            OP_DUP
            { label_hash_script() }
            { group[2].to_vec() }
            OP_EQUAL
            OP_TOALTSTACK
            { label_hash_script() }
            { group[3].to_vec() }
            OP_EQUAL
            OP_FROMALTSTACK
            OP_BOOLOR
            OP_FROMALTSTACK
            OP_BOOLOR
            OP_FROMALTSTACK
            OP_BOOLOR
            OP_VERIFY
        }
        OP_TRUE
    }
}

pub fn verify_verifier_assert_script_lamport(
    prover_lamport_pubkey: &OperatorAssertPublicKey,
    label_hashes: &[WireHash; INPUT_WIRE_NUM],
) -> Script {
    assert_eq!(prover_lamport_pubkey.len(), INPUT_WIRE_NUM / LAMPORT_FRAGMENTS_PER_STACK_ITEM);
    script! {
        for wire_hash in label_hashes.iter() {
            OP_DUP
            { label_hash_script() }
            { wire_hash.true_label_hash.to_vec() }
            OP_EQUAL
            OP_IF
                OP_DROP
                { 1 }
            OP_ELSE
                { label_hash_script() }
                { wire_hash.false_label_hash.to_vec() }
                OP_EQUALVERIFY
                { 0 }
            OP_ENDIF
            OP_TOALTSTACK
        }
        for group in prover_lamport_pubkey.iter().rev() {
            OP_FROMALTSTACK
            OP_IF
                OP_FROMALTSTACK
                OP_IF
                    { group[3].to_vec() }
                OP_ELSE
                    { group[2].to_vec() }
                OP_ENDIF
            OP_ELSE
                OP_FROMALTSTACK
                OP_IF
                    { group[1].to_vec() }
                OP_ELSE
                    { group[0].to_vec() }
                OP_ENDIF
            OP_ENDIF
                OP_SWAP
                { label_hash_script() }
                OP_EQUALVERIFY
        }
        OP_TRUE
    }
}

pub fn verify_prover_assert_script_512_wire(
    prover_wots_pubkey: &<Wots64 as Wots>::PublicKey,
) -> Script {
    script! {
        { Wots64::checksig_verify_and_clear_stack(prover_wots_pubkey) }
        OP_TRUE
    }
}

pub fn verify_verifier_assert_script_512_wire(
    prover_wots_pubkey: &<Wots64 as Wots>::PublicKey,
    label_hashes: &[WireHash; 512],
) -> Script {
    script! {
        for byte_hashes in label_hashes.chunks(8).rev() {
            for wire_hashes in byte_hashes.chunks(4).rev() {
                { 0 }
                for (bit_index, wire_hash) in wire_hashes.iter().enumerate().rev() {
                    OP_SWAP
                    OP_DUP
                    { label_hash_script() }
                    { wire_hash.true_label_hash.to_vec() }
                    OP_EQUAL
                    OP_IF
                        OP_DROP
                        { 1 << bit_index }
                        OP_ADD
                    OP_ELSE
                        { label_hash_script() }
                        { wire_hash.false_label_hash.to_vec() }
                        OP_EQUALVERIFY
                    OP_ENDIF
                }
                OP_TOALTSTACK
            }
        }
        { Wots64::checksig_verify(prover_wots_pubkey) }
        for _ in 0..(Wots64::MSG_BYTE_LEN * 2) {
            OP_FROMALTSTACK
            OP_EQUALVERIFY
        }
        OP_TRUE
    }
}

pub fn verify_prover_assert_script_768_wire(
    prover_wots_pubkey: &<Wots96 as Wots>::PublicKey,
) -> Script {
    script! {
        { Wots96::checksig_verify_and_clear_stack(prover_wots_pubkey) }
        OP_TRUE
    }
}

pub fn verify_verifier_assert_script_768_wire(
    prover_wots_pubkey: &<Wots96 as Wots>::PublicKey,
    label_hashes: [WireHash; 768],
) -> Script {
    script! {
        for byte_hashes in label_hashes.chunks(8).rev() {
            { 0 }
            for (bit_index, wire_hash) in byte_hashes.iter().enumerate().rev() {
                OP_SWAP
                OP_DUP
                { label_hash_script() }
                { wire_hash.true_label_hash.to_vec() }
                OP_EQUAL
                OP_IF
                    OP_DROP
                    { 1 << bit_index }
                    OP_ADD
                OP_ELSE
                    { label_hash_script() }
                    { wire_hash.false_label_hash.to_vec() }
                    OP_EQUALVERIFY
                OP_ENDIF
            }
            OP_TOALTSTACK
        }
        { Wots96::checksig_verify(prover_wots_pubkey) }
        for _ in 0..Wots96::MSG_BYTE_LEN {
            OP_FROMALTSTACK
            OP_EQUALVERIFY
        }
        OP_TRUE
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bitvm::execute_script;
    use rand::RngCore;

    #[test]
    fn test_verify_verifier_assert_script_512_wire() {
        let secret = Wots64::generate_secret_key();
        let public_key = Wots64::generate_public_key(&secret);

        let true_labels: Vec<Vec<u8>> = (0..512)
            .map(|i| {
                let mut label = vec![0x54; 20];
                label[0] = (i & 0xff) as u8;
                label[1] = (i >> 8) as u8;
                label
            })
            .collect();
        let false_labels: Vec<Vec<u8>> = (0..512)
            .map(|i| {
                let mut label = vec![0x46; 20];
                label[0] = (i & 0xff) as u8;
                label[1] = (i >> 8) as u8;
                label
            })
            .collect();

        let mut msg: [u8; 64] = [0; 64];
        rand::thread_rng().fill_bytes(&mut msg);

        let mut bits = [false; 512];
        for i in 0..512 {
            bits[i] = (msg[i / 8] >> (i % 8)) & 1 == 1;
        }

        let label_hashes = std::array::from_fn(|i| WireHash {
            true_label_hash: label_hash(&true_labels[i]),
            false_label_hash: label_hash(&false_labels[i]),
        });
        let selected_labels: Vec<Vec<u8>> = (0..512)
            .map(|i| if bits[i] { true_labels[i].clone() } else { false_labels[i].clone() })
            .collect();

        let s = script! {
            { Wots64::sign_to_raw_witness(&secret, &msg) }
            for wire_index in 0..512 {
                { selected_labels[wire_index].clone() }
            }
            { verify_verifier_assert_script_512_wire(&public_key, &label_hashes) }
        };
        println!("verifier assert full script size: {}", s.len());
        let result = execute_script(s);
        println!("verifier assert max stack item size: {:?}", result.stats.max_nb_stack_items);
        assert!(result.success);
        assert_eq!(result.final_stack.len(), 1);
    }

    #[test]
    fn test_wrongly_challenged_script_multiple_hashlocks() {
        let labels =
            [b"first preimage".to_vec(), b"second preimage".to_vec(), b"third preimage".to_vec()];
        let hashlocks: Vec<LabelHash> = labels.iter().map(label_hash).collect();

        let s = script! {
            { labels.to_vec() }
            { wrongly_challenged_hashlocks_script(&hashlocks) }
        };
        let result = execute_script(s);
        assert!(result.success);
        assert_eq!(result.final_stack.len(), 1);
    }

    #[test]
    fn test_native_lamport_assert_and_challenge_uses_508_wires() {
        assert_eq!(INPUT_WIRE_NUM, 508);
        let secrets: OperatorAssertSecretKey = (0..INPUT_WIRE_NUM)
            .map(|wire| {
                let mut zero = [0x30; 16];
                let mut one = [0x31; 16];
                zero[0] = (wire & 0xff) as u8;
                one[0] = (wire & 0xff) as u8;
                [zero, one]
            })
            .collect();
        let public_key = lamport_public_key(&secrets);
        let bits = (0..INPUT_WIRE_NUM).map(|wire| wire % 3 == 0).collect::<Vec<_>>();
        let signature = lamport_sign(&secrets, &bits);
        let labels = bits
            .iter()
            .enumerate()
            .map(|(wire, bit)| {
                let mut label = vec![if *bit { 0x54 } else { 0x46 }; 16];
                label[0] = (wire & 0xff) as u8;
                label
            })
            .collect::<Vec<_>>();
        let label_hashes = std::array::from_fn(|wire| {
            let mut false_label = vec![0x46; 16];
            let mut true_label = vec![0x54; 16];
            false_label[0] = (wire & 0xff) as u8;
            true_label[0] = (wire & 0xff) as u8;
            WireHash {
                true_label_hash: label_hash(&true_label),
                false_label_hash: label_hash(&false_label),
            }
        });

        let assert_result = execute_script(script! {
            { signature.clone() }
            { verify_prover_assert_script_lamport(&public_key) }
        });
        assert!(assert_result.success);

        let challenge_result = execute_script(script! {
            { signature.clone() }
            { pack_labels_for_forward_read(&labels) }
            { verify_verifier_assert_script_lamport(&public_key, &label_hashes) }
        });
        assert!(challenge_result.success);

        let mut tampered_signature = signature;
        tampered_signature[0][0] ^= 1;
        let tampered_result = execute_script(script! {
            { tampered_signature }
            { verify_prover_assert_script_lamport(&public_key) }
        });
        assert!(!tampered_result.success);
    }

    #[test]
    fn test_wrongly_challenged_script_accepts_one_selected_preimage() {
        let selected = b"selected finalized preimage".to_vec();
        let wrong = b"wrong finalized preimage".to_vec();
        let hashlock = label_hash(&selected);

        let valid = execute_script(script! {
            { selected }
            { wrongly_challenged_hashlock_script(&hashlock) }
        });
        assert!(valid.success);

        let invalid = execute_script(script! {
            { wrong }
            { wrongly_challenged_hashlock_script(&hashlock) }
        });
        assert!(!invalid.success);
    }

    #[test]
    fn test_verify_verifier_assert_script_768_wire() {
        let secret = Wots96::generate_secret_key();
        let public_key = Wots96::generate_public_key(&secret);

        let true_labels: Vec<Vec<u8>> = (0..768)
            .map(|i| {
                let mut label = vec![0x54; 20];
                label[0] = (i & 0xff) as u8;
                label[1] = (i >> 8) as u8;
                label
            })
            .collect();
        let false_labels: Vec<Vec<u8>> = (0..768)
            .map(|i| {
                let mut label = vec![0x46; 20];
                label[0] = (i & 0xff) as u8;
                label[1] = (i >> 8) as u8;
                label
            })
            .collect();

        let mut msg: [u8; 96] = [0; 96];
        rand::thread_rng().fill_bytes(&mut msg);

        let mut bits = [false; 768];
        for i in 0..768 {
            bits[i] = (msg[i / 8] >> (i % 8)) & 1 == 1;
        }

        let label_hashes = std::array::from_fn(|i| WireHash {
            true_label_hash: label_hash(&true_labels[i]),
            false_label_hash: label_hash(&false_labels[i]),
        });
        let selected_labels: Vec<Vec<u8>> = (0..768)
            .map(|i| if bits[i] { true_labels[i].clone() } else { false_labels[i].clone() })
            .collect();

        let s = script! {
            { Wots96::sign_to_raw_witness(&secret, &msg) }
            for wire_index in 0..768 {
                { selected_labels[wire_index].clone() }
            }
            { verify_verifier_assert_script_768_wire(&public_key, label_hashes) }
        };
        println!("verifier assert full script size: {}", s.len());
        let result = execute_script(s);
        println!("verifier assert max stack item size: {:?}", result.stats.max_nb_stack_items);
        assert!(result.success);
        assert_eq!(result.final_stack.len(), 1);
    }
}
