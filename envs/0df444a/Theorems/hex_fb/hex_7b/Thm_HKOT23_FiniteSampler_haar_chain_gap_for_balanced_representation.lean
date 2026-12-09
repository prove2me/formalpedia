-- Prove2me | Theorems.hex_fb.hex_7b.Thm_HKOT23_FiniteSampler_haar_chain_gap_for_balanced_representation
-- name    : HKOT23.FiniteSampler.haar_chain_gap_for_balanced_representation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:38.605411+00:00
-- url     : https://prove2.me/theorems/fb7b23b0-a436-5f61-a233-614da2dd26ec
-- title:
--   Nearest-neighbor Haar moment gap for the balanced representation
-- statement:
--   The continuous balanced moment representation inherits the nearest-neighbor Haar-chain contraction with the explicit inverse-linear gap. This instantiates the proved compact-group theorem for the moments used in HKOT.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Theorems.hex_b0.hex_f5.Thm_HKOT23_FiniteSampler_balanced_moment_representation
import Theorems.hex_fd.hex_b3.Thm_ConstGapCircuits_unitary_chain_gap
open Matrix HKOT23 HKOT23.FiniteSampler ConstGapCircuits

open Classical in
theorem HKOT23.FiniteSampler.haar_chain_gap_for_balanced_representation (b k : ℕ) (hb : 2 ≤ b) (e : ConstGapCircuits.Qubits b ≃ Fin (2^b)) :
    ∃ (ρ : ConstGapCircuits.UnitaryRep (SU b))
      (s : MomentIndex (2^b) k ≃ Fin ρ.dim),
      (∀ U : SU b, (ρ.hom U).val =
        Matrix.reindex s s (tpeMomentMatrix (k:=k) (Matrix.reindex e e U.val))) ∧
      ConstGapCircuits.opNorm
        (ConstGapCircuits.chainProjector b ConstGapCircuits.localUnitary ρ -
          ConstGapCircuits.invariantProjector ρ) ≤
          1 - 1/(9*(2:ℝ)^45*((b-1:ℕ):ℝ)) := by sorry
