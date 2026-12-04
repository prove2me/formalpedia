-- Prove2me | Theorems.hex_ed.hex_b0.Thm_GlobalTheory_T_exists_intersectionForm_picard_doubleSpace
-- name    : GlobalTheory.T.exists_intersectionForm_picard_doubleSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:08:22.039889+00:00
-- url     : https://prove2.me/theorems/edb07677-516b-5d51-bb27-a1028c2ae4f0
-- title:
--   T: exists intersection Form picard double Space
-- statement:
--   The T construction uses the exists intersection Form picard double Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntersectionFormPicardDoubleSpaceStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntersectionFormPicardDoubleSpaceStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntersectionFormPicardDoubleSpace
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_27.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntersectionFormPicardDoubleSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_intersectionForm_picard_doubleSpace : ∀ (F : Type) [Field F] (Y : Var F) (W : Dbl Y), W.Small → ∃ T : MultilinearMap ℤ (fun _ : Fin (Y.dim + 1) => Pic W.Z) ℤ, (∀ (σ : Equiv.Perm (Fin (Y.dim + 1))) (y : Fin (Y.dim + 1) → Pic W.Z), T (y ∘ σ) = T y) ∧ ∀ y : Fin (Y.dim + 1) → CartierDiv W.Z, T (fun i => toPic (y i)) = W.num y := by sorry
