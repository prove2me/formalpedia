-- Prove2me | Theorems.hex_fa.hex_cb.Thm_GlobalTheory_AutFunCompare_mem_unipRad_colSpan
-- name    : GlobalTheory.AutFunCompare.mem_unipRad_colSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:52:52.145546+00:00
-- url     : https://prove2.me/theorems/facb45bc-cf58-4748-bea6-eff54d93b0b2
-- title:
--   Aut Fun Compare: mem unip Rad col Span
-- statement:
--   The Aut Fun Compare construction uses the mem unip Rad col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L102-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L102-L133

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
variable (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.AutFunCompare.mem_unipRad_colSpan {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) E) (g : HA R hc.sig V.gram) :
    g ∈ unipRad hc V R (colSpan V C) ↔
      ((HA.mat R hc.sig V.gram g).1 - 1) * C.map (inclR (F := F) R) = 0 ∧
      ∀ x : Fin V.rank → E, (cT (hc.sig : E →+* E) C * V.gram) *ᵥ x = 0 →
        ∃ a, ((HA.mat R hc.sig V.gram g).1 - 1) *ᵥ (fun i => inclR (F := F) R (x i)) =
          C.map (inclR (F := F) R) *ᵥ a := by sorry
