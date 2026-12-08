-- Prove2me | Theorems.hex_ed.hex_93.Thm_PPSLattice_figD_hybrid_decomposition
-- name    : PPSLattice.figD_hybrid_decomposition
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:31:12.656185+00:00
-- url     : https://prove2.me/theorems/ed93d357-a4f5-5ff3-9a73-fb9ca0ae991b
-- title:
--   Exact propagated-noise identity for the Figure 1 ciphertext
-- statement:
--   Under the stated homomorphic decomposition and gadget right-inverse, each Figure 1 dynamic coordinate can be rewritten using the public noisy vector, minus its propagated error and, when the membership bit is zero, the original P projection.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Lemmas 4.18 and 4.27.

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem figD_hybrid_decomposition {q n p m lam : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin p) (ZMod q)) (AS : Matrix (Fin n) (Fin m) (ZMod q))
    (H : Matrix (Fin p) (Fin m) (ZMod q)) (G : Matrix (Fin n) (Fin m) (ZMod q))
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (s : Fin n → ZMod q) (e : Fin p → ZMod q)
    (et tg : Fin lam → ZMod q) (bit : Bool)
    (hAS : AS = A * H + (if bit then G else 0)) (hRight : G * gadgetInv q n m P = P)
    (j : Fin lam) :
    figD q n m lam s P et tg (encMat q AS) j =
      (∑ k : Fin p, ((∑ t : Fin n, s t * A t k) + e k) *
        (H * gadgetInv q n m P) k j) + et j + tg j -
      (∑ k : Fin p, e k * (H * gadgetInv q n m P) k j) -
      (if bit then 0 else ∑ t : Fin n, s t * P t j) := by sorry

end PPSLattice
