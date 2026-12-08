-- Prove2me | Theorems.hex_ef.hex_f7.Thm_GlobalTheory_HeckeLiftsCompare_exists_local
-- name    : GlobalTheory.HeckeLiftsCompare.exists_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:00:34.01656+00:00
-- url     : https://prove2.me/theorems/eff7834c-52da-5631-b15f-3916b1260a07
-- title:
--   Hecke Lifts Compare: exists local
-- statement:
--   The Hecke Lifts Compare construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean#L144-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean#L144-L171

import Mathlib
import Definitions.hex_33.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalTransferIntertwiners
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalizationParts
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_IdemModTwo_exists_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.HeckeLiftsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000

theorem GlobalTheory.HeckeLiftsCompare.exists_local (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1) {P : Pl D.host.E} (hP : IsConjPl P P)
    (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → ¬ IsConjPl PP PP) :
    ∃ Lc : Subgroup (Bridge.Gf V), (∀ x, x ∈ Lc ↔ IndefiniteRowSideFullHecke.LocalHeckeLifts.IsLocAt V P x) ∧ HkB.LocSplit (levEnv V β L).J Lc ∧
      (∀ k : (levEnv V β L).J, (k : Bridge.Gf V) ∈ Lc → (levEnv V β L).χ k = 1) ∧
      ∀ x ∈ Lc, ∃ B : Finset (Bridge.Gf V), (∀ a ∈ B, a ∈ Lc) ∧ Bridge.IsDC (levEnv V β L).J x B := by sorry
