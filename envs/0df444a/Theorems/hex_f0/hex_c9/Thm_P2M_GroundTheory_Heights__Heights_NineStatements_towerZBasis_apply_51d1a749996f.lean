-- Prove2me | Theorems.hex_f0.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_towerZBasis_apply_51d1a749996f
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_towerZBasis_apply_51d1a749996f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:01.446015+00:00
-- url     : https://prove2.me/theorems/f0c997fd-88eb-507e-8e82-997d1fb3c2b3
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements tower ZBasis apply 51d1a749996f: P2 M Ground Theory Heights  Heights Nine Statements tower ZBasis apply 51d1a749996f
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements tower ZBasis apply 51d1a749996f construction uses the P2 M Ground Theory Heights  Heights Nine Statements tower ZBasis apply 51d1a749996f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L24-L27

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
variable {Em : Type} [Field Em] [NumberField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_towerZBasis_apply_51d1a749996f {M : Type} [AddCommGroup M] [Module (𝓞 Em) M] {ρ : ℕ} {v : Fin ρ → M}
    (hv : LinearIndependent (𝓞 Em) v) (p : Fin ρ × (Em →+* ℂ)) :
    (towerZBasis hv p : M) = RingOfIntegers.basis Em (equivReindex Em p.2) • v p.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«towerZBasis_apply» := P2M_GroundTheory_Heights__Heights_NineStatements_towerZBasis_apply_51d1a749996f
