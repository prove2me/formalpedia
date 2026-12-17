-- Prove2me | Theorems.hex_f4.hex_b6.Thm_P2M_GlobalTheory_TorRef_RefineCones_toReal_mem_psdCone__d4e233786070
-- name    : P2M_GlobalTheory_TorRef_RefineCones_toReal_mem_psdCone__d4e233786070
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:53:53.595231+00:00
-- url     : https://prove2.me/theorems/f4b65b5c-30a4-52bc-a2d4-ef14769dea6b
-- title:
--   P2 M Global Theory Tor Ref Refine Cones to Real mem psd Cone  d4e233786070: P2 M Global Theory Tor Ref Refine Cones to Real mem psd Cone  d4e233786070
-- statement:
--   The P2 M Global Theory Tor Ref Refine Cones to Real mem psd Cone  d4e233786070 construction uses the P2 M Global Theory Tor Ref Refine Cones to Real mem psd Cone  d4e233786070 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConesOfPhiDivisor.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConesOfPhiDivisor.lean#L24-L28

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_0a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEqMonomialBoundaryFormStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEqStatement
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBoundaryIdealGeneratedStatement
import Definitions.hex_20.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConesOfPhiDivisor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.RefineCones

theorem P2M_GlobalTheory_TorRef_RefineCones_toReal_mem_psdCone__d4e233786070 {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {X : Type} [AddCommGroup X]
    [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] {β : LinearMap.BilinForm ℤ X} (hβ : β ∈ balForms H.bar X)
    (hp : ∀ y, 0 ≤ β y y) : toReal β ∈ psdCone H.bar X := by sorry

alias «GlobalTheory».«TorRef».«RefineCones».«toReal_mem_psdCone'» := P2M_GlobalTheory_TorRef_RefineCones_toReal_mem_psdCone__d4e233786070
