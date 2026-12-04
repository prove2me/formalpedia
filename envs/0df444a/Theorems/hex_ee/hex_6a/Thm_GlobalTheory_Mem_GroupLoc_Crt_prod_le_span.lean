-- Prove2me | Theorems.hex_ee.hex_6a.Thm_GlobalTheory_Mem_GroupLoc_Crt_prod_le_span
-- name    : GlobalTheory.Mem.GroupLoc.Crt.prod_le_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:59:58.500486+00:00
-- url     : https://prove2.me/theorems/ee6a22d2-cb88-5e9b-b162-01fc2c331386
-- title:
--   Crt: prod le span
-- statement:
--   The Crt construction uses the prod le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InModIffForallPlaceMemSpanModulo.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InModIffForallPlaceMemSpanModulo.lean#L42-L67

import Mathlib
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InModIffForallPlaceMemSpanModulo
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GroupLoc GlobalTheory.Mem.GroupLoc.Crt

theorem GlobalTheory.Mem.GroupLoc.Crt.prod_le_span {O : Type*} [CommRing O] [IsDedekindDomain O] {g : O} (hg : g ≠ 0)
    (hsq : ∀ w : HeightOneSpectrum O, g ∉ w.asIdeal ^ 2) (s : Finset (HeightOneSpectrum O))
    (hs : ∀ w : HeightOneSpectrum O, g ∈ w.asIdeal → w ∈ s) :
    ∏ w ∈ s, w.asIdeal ≤ Ideal.span {g} := by sorry
