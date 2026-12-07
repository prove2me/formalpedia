-- Prove2me | Theorems.hex_f4.hex_49.Thm_GlobalTheory_ArchSch_darboux_rho_acts_sch
-- name    : GlobalTheory.ArchSch.darboux_rho_acts_sch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:50.567834+00:00
-- url     : https://prove2.me/theorems/f4492b2a-f9f8-5fdc-8375-485fee79c6a9
-- title:
--   Arch Sch: darboux rho acts sch
-- statement:
--   The Arch Sch construction uses the darboux rho acts sch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchroedingerArchimedeanActs.lean#L14-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchroedingerArchimedeanActs.lean#L14-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchroedingerArchimedeanActs
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.darboux_rho_acts_sch {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {V : Type} [AddCommGroup V]
    [Module (AF F) V] {B : V → V → AF F} (d : Darboux B κ) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (z : V)
    (hz : At (evI F) z) (f g : SInf F κ)
    (hg : ⇑g = sch (trP F κ) (arch F (d.e z).1) (arch F (d.e z).2) ⇑f) :
    Acts (evI F) (d.rho ψ z) ⇑f ⇑g := by sorry
