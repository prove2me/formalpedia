-- Prove2me | Theorems.hex_eb.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_rename_divDiff_natAdd_monomial_c4ca9fbc660d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_rename_divDiff_natAdd_monomial_c4ca9fbc660d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:16.711489+00:00
-- url     : https://prove2.me/theorems/eb0975e8-bd01-5329-9686-57edcf9aa309
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent rename div Diff nat Add monomial c4ca9fbc660d: P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independe
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent rename div Diff nat Add monomial c4ca9fbc660d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent rename div Diff nat Add monomial c4ca9fbc660d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L57-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L57-L105

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_rename_divDiff_natAdd_monomial_c4ca9fbc660d {N r : ℕ} (l : Fin r) (α : Fin N →₀ ℕ) (c : ℤ)
    (Q : MvPolynomial (Fin r) ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.natAdd N l)
        (rename (Fin.castAdd r) (monomial α c) * rename (Fin.natAdd N) Q)) =
      rename (fun i : Fin N => (Sum.inr (Fin.castAdd r i) : Fin (N + r) ⊕ Fin (N + r))) (monomial α c) *
        rename (Sum.map (Fin.natAdd N) (Fin.natAdd N))
          (rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff l Q)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagFurtherTerm_independent».«rename_divDiff_natAdd_monomial» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_rename_divDiff_natAdd_monomial_c4ca9fbc660d
