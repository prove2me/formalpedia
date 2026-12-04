-- Prove2me | Theorems.hex_ea.hex_09.Thm_GlobalTheory_PsCo_PcEF_PhysicalTorus_prod_mode
-- name    : GlobalTheory.PsCo.PcEF.PhysicalTorus.prod_mode
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:35.896321+00:00
-- url     : https://prove2.me/theorems/ea095876-87b8-5edc-8b97-59109146c1c0
-- title:
--   Physical Torus: prod mode
-- statement:
--   The Physical Torus construction uses the prod mode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L16-L21

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.PhysicalTorus.prod_mode (ε : Fin n → Bool) {p : Fin n × Fin n → Prop} [Fintype (Subtype p)]
    (hp : ∀ x, p x ↔ ε x.1 = true ∧ ε x.2 = false) (f : Fin n × Fin n → ℂ) :
    ∏ x : Subtype p, f x.1 =
      ∏ i ∈ univ.filter (fun i => ε i = true), ∏ a ∈ univ.filter (fun a => ε a = false), f (i, a) := by sorry
