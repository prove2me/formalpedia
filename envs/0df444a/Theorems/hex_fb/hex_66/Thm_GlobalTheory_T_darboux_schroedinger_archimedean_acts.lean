-- Prove2me | Theorems.hex_fb.hex_66.Thm_GlobalTheory_T_darboux_schroedinger_archimedean_acts
-- name    : GlobalTheory.T.darboux_schroedinger_archimedean_acts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:00.634871+00:00
-- url     : https://prove2.me/theorems/fb661928-5239-5493-a7de-847c617dced7
-- title:
--   T: darboux schroedinger archimedean acts
-- statement:
--   The T construction uses the darboux schroedinger archimedean acts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchroedingerArchimedeanActsStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchroedingerArchimedeanActsStatement.lean#L13-L16

import Mathlib
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchroedingerArchimedeanActs
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_48.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchroedingerArchimedeanActsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.darboux_schroedinger_archimedean_acts : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {V : Type} [AddCommGroup V] [Module (AF F) V]
    {B : V → V → AF F} (d : Darboux B κ) (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ z : V, At (evI F) z →
    ∀ f g : SInf F κ, ⇑g = sch (trP F κ) (arch F (d.e z).1) (arch F (d.e z).2) ⇑f → Acts (evI F) (d.rho ψ z) ⇑f ⇑g := by sorry
