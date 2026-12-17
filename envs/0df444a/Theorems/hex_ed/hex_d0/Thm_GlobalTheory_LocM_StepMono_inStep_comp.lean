-- Prove2me | Theorems.hex_ed.hex_d0.Thm_GlobalTheory_LocM_StepMono_inStep_comp
-- name    : GlobalTheory.LocM.StepMono.inStep_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:05.928091+00:00
-- url     : https://prove2.me/theorems/edd0b00f-fa33-50a1-989f-ae14e87b7bc9
-- title:
--   Step Mono: in Step comp
-- statement:
--   The Step Mono construction uses the in Step comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsOfMap.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsOfMap.lean#L18-L31

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.LocM.MapComp
open GlobalTheory.LocM.CommonMod
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepMono
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.StepMono.inStep_comp {Z' Z B : Mdl Y i₀} {f : Z'.X ⟶ Z.X} {g : Z.X ⟶ B.X} (hf : IsMap Z' Z f) (hg : IsMap Z B g)
    {σ : E →+* ℂ} {r : ℕ} {k : Type} [Field k] {w : Sp k ⟶ Z'.X} {v : Sp (DualNumber k) ⟶ B.t.G.left}
    (h : InStep Z' B σ r w v) : InStep Z B σ r (w ≫ f) v := by sorry
