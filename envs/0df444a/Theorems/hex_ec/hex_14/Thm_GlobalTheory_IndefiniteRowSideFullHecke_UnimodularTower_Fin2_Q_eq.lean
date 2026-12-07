-- Prove2me | Theorems.hex_ec.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnimodularTower_Fin2_Q_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower.Fin2.Q_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:57:24.282236+00:00
-- url     : https://prove2.me/theorems/ec14728e-a684-5e21-9090-50e7f2bb2f76
-- title:
--   Fin2: Q eq
-- statement:
--   The Fin2 construction uses the Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/UnimodularTower.lean#L209-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/UnimodularTower.lean#L209-L210

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_6e.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_UnimodularTower
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_6a.hex_84.Thm_ReciprocityTheory_ReducedBases_T2_Q_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChainOnto
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {c : Com D} {u : D.what₂.Word}
variable {j : ℕ} {N : Node c u 0 j} {T : HSp D} {top : RowOn T}

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower.Fin2.Q_eq (e : Fin2 N top) (P₁ P₂ φ g) (F : GA D T → ℂ) :
    e.t.Q φ (e.t.s.om (g, 1) (e.p₁.pt P₁)) (e.p₂.pt P₂) F = ∫ h' in e.t.vT.𝓕, F h' * e.inner P₁ P₂ φ g h' ∂e.t.vT.μ := by sorry
