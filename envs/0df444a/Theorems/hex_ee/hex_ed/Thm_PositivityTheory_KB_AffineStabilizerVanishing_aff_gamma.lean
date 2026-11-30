-- Prove2me | Theorems.hex_ee.hex_ed.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_gamma
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.aff_gamma
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:22.038015+00:00
-- url     : https://prove2.me/theorems/eeed3eb5-6cb6-512d-9d47-f228a681f08a
-- title:
--   Affine Stabilizer Vanishing: aff gamma
-- statement:
--   The Affine Stabilizer Vanishing construction uses the aff gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Affine.lean#L100-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Affine.lean#L100-L222

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.AffineStabilizerVanishing.aff_gamma (π : 𝓞 L) (hπ : Prime π) (n r : ℕ) (hn : 1 ≤ n) (c : Gm L (n + r)) (i : Fin r)
    (hi : ((c⁻¹ : Gm L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) (Fin.natAdd n i) ⟨0, by omega⟩ ∉
      Ideal.span {π}) :
    ∃ (y : Fin (n + r) → L) (G : GK L (n + r)) (γ : Gm L (n + r)),
      (G : Matrix (Fin (n + r)) (Fin (n + r)) L) =
        1 + vecMulVec (y - Pi.single (Fin.natAdd n i) 1) (Pi.single (Fin.natAdd n i) 1) ∧
      toK L (n + r) γ = qel L (n + r) π hπ.ne_zero * toK L (n + r) c * G := by sorry
