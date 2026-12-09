-- Prove2me | Theorems.hex_de.hex_ef.Thm_GlobalTheory_RowLevel_Std_isolate
-- name    : GlobalTheory.RowLevel.Std.isolate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:45:38.410342+00:00
-- url     : https://prove2.me/theorems/deef73c9-e478-5166-99eb-5bcc7d221d4f
-- title:
--   Std: isolate
-- statement:
--   The Std construction uses the isolate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftLaws.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftLaws.lean#L133-L137

import Mathlib
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetLaw
import Definitions.hex_34.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLocalSourceLevelCharacter
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FoldrExtract
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdLocalParts
import Definitions.hex_c9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftLaws
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel
open GlobalTheory GlobalTheory.RowLevel GlobalTheory.RowLevel.Std
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel

theorem GlobalTheory.RowLevel.Std.isolate {D : D7} {c : Comm D} {v : VCom c} {n : ℕ} (G : Fin n → GLoc v) (hc : IsStdChar D c.ψ (-1)) (hv : v.Is) (hG : GPin G)
    (j : ℕ) (hj : j + 1 < D.R.m) (f : WO (c.V j) (c.V (j + 1)) → ℂ)
    (hf : Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· ∈ v.gP) f) (i : Fin n) :
    ∃ g, Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· = (G i).q.v) g ∧ comb c.ψ _ _ (v.eG j) f = comb c.ψ _ _ ((G i).eg j) g := by sorry
