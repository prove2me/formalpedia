-- Prove2me | Theorems.hex_ef.hex_3b.Thm_GlobalTheory_CongSelfDual_inId_hform
-- name    : GlobalTheory.CongSelfDual.inId_hform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:12:39.277377+00:00
-- url     : https://prove2.me/theorems/ef3bfd4d-8df9-55d7-b7ff-3635d2287124
-- title:
--   Cong Self Dual: in Id hform
-- statement:
--   The Cong Self Dual construction uses the in Id hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryLatticeCongruenceMemConjugateIdealInf.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryLatticeCongruenceMemConjugateIdealInf.lean#L132-L144

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_a6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryLatticeCongruenceMemConjugateIdealInf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CongSelfDual
variable {D : D7}
local notation "σA" => Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)
local notation "ιA" => Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)

theorem GlobalTheory.CongSelfDual.inId_hform {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hsd : IsSelfDualC V Λ)
    {β : GL (Fin V.rank) (Lev.EAf D)} (hfr : Formalism.L2.DIV.IsFrame β Λ) {𝔪 : Ideal (𝓞 D.host.E)}
    {a b : Fin V.rank → Lev.EAf D} (ha : a ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ)
    (hb : b ∈ Formalism.L2.Herm.hatL (F := D.host.F) (𝔪 • Λ)) :
    GlobalTheory.FrameIdeal.InId (F := D.host.F) 𝔪 (Formalism.UG.hform σA (V.gram.map ιA) a b) := by sorry
