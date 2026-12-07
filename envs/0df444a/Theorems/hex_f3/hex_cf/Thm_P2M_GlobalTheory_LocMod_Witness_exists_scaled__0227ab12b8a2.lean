-- Prove2me | Theorems.hex_f3.hex_cf.Thm_P2M_GlobalTheory_LocMod_Witness_exists_scaled__0227ab12b8a2
-- name    : P2M_GlobalTheory_LocMod_Witness_exists_scaled__0227ab12b8a2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:27:12.345749+00:00
-- url     : https://prove2.me/theorems/f3cf189d-93d6-5564-811d-e84fb0acad55
-- title:
--   P2 M Global Theory Loc Mod Witness exists scaled  0227ab12b8a2: P2 M Global Theory Loc Mod Witness exists scaled  0227ab12b8a2
-- statement:
--   The P2 M Global Theory Loc Mod Witness exists scaled  0227ab12b8a2 construction uses the P2 M Global Theory Loc Mod Witness exists scaled  0227ab12b8a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L388-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L388-L395

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
open GlobalTheory.LocMod.Witness
open GlobalTheory.SplitHalf
open scoped Topology
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {S T : HSp D}
  (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
include hS hT
omit hS hT

theorem P2M_GlobalTheory_LocMod_Witness_exists_scaled__0227ab12b8a2 {N : ℕ} {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (F : Frame k N Z)
    (τ : Z → Z') (hτ : Function.Injective τ) (hc : Fintype.card Z = Fintype.card Z') (t : Z → k) (ht : ∀ z, t z ≠ 0) :
    ∃ F' : Frame k N Z', ∀ r z, F'.β r (τ z) = t z * F.β r z := by sorry

alias «GlobalTheory».«LocMod».«Witness».«exists_scaled'» := P2M_GlobalTheory_LocMod_Witness_exists_scaled__0227ab12b8a2
