-- Prove2me | Theorems.hex_fc.hex_4b.Thm_PPSLattice_FiniteCoins_construction46_decode_guarded
-- name    : PPSLattice.FiniteCoins.construction46_decode_guarded
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:57:52.105536+00:00
-- url     : https://prove2.me/theorems/fc4bcd87-4cab-5bc0-ae2c-4774a1898140
-- title:
--   Exact correctness of the Construction 4.6 decoder on guarded realized ciphertexts
-- statement:
--   The original Construction 4.6 decoder recovers the payload on every honest, guarded ciphertext if the integer noise bounds fit the guard budget, the homomorphic identity holds, the garbled circuit evaluates to Figure 1, and the output encoding and mask satisfy their original widths. No approximation enters this conclusion.
-- source:
--   Claim 4.10 and Figure 1 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_69.hex_ce.Def_PPSLattice_normInf
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Theorems.hex_ed.hex_93.Thm_PPSLattice_figD_hybrid_decomposition
import Theorems.hex_53.hex_56.Thm_PPSLattice_tgLaw_rounding_stable
open QAlgorithms.Complexity
open scoped BigOperators ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem construction46_decode_guarded
    (P : Params) (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (lam N i : ℕ) (S : Finset ℕ)
    (mu key encAS nonce garbled : Str) (T U : ℕ)
    (hi : i ∈ S) (hmu : mu.length = lam) (hq : 4*P.B lam N+3 < P.q lam N)
    (hMask : garbled.length ≤ (F.eval key nonce).length)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N * P.m lam N)) (ZMod (P.q lam N)))
    (AS : Matrix (Fin (P.n lam N)) (Fin (P.m lam N)) (ZMod (P.q lam N)))
    (s : Fin (P.n lam N) → ZMod (P.q lam N)) (e : Fin (Nat.clog 2 N * P.m lam N) → ℤ)
    (Pm : Matrix (Fin (P.n lam N)) (Fin lam) (ZMod (P.q lam N)))
    (et : Fin lam → ℤ) (tg : Fin lam → ZMod (P.q lam N)) (r : List ℕ)
    (he : ∀ k, |e k| ≤ (T : ℤ)) (het : ∀ j, |et j| ≤ (U : ℤ))
    (hTags : ∀ j, tg j ∈ (tgLaw (P.q lam N) (P.B lam N)).support)
    (hCoins : ∀ k, r.getD k 0 < 2^(Nat.clog 2 (P.q lam N)+lam)/(P.q lam N))
    (hEval : G.eval garbled encAS =
      figOut (P.q lam N) (P.n lam N) (P.m lam N) N lam A s (fun k => (e k : ZMod (P.q lam N))) Pm
        (fun j => (et j : ZMod (P.q lam N))) tg i mu r (encMat (P.q lam N) AS))
    (hAS : AS = (A-kronG (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) (encvec N i)) *
      H.evalFX (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) A (memCircuit N S) (encvec N i) +
      gadget (P.q lam N) (P.n lam N) (P.m lam N))
    (hBudget : U + (Nat.clog 2 N * P.m lam N) * P.m lam N * T *
      normInf (H.evalFX (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) A
        (memCircuit N S) (encvec N i)) ≤ P.B lam N) :
    (construction46 P K sC H F G).decode lam N (encMat (P.q lam N) A) S (BeyondDS.tup [key,encAS]) i
      (BeyondDS.tup [nonce,xorStr (F.eval key nonce) garbled]) = some mu := by sorry

end PPSLattice.FiniteCoins
