-- Prove2me | Theorems.hex_fd.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_NoCommonZero_rd
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.NoCommonZero.rd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:21:36.283248+00:00
-- url     : https://prove2.me/theorems/fd53cd9a-7582-5676-89aa-cdc47e95a9e0
-- title:
--   No Common Zero: rd
-- statement:
--   The No Common Zero construction uses the rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L45-L51

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.NoCommonZero.rd {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {s : Set (Rul Xo c)}
    (h : NoCommonZero Xo c σ s) {r : ℕ} (U : Unf Xo c σ r) (k : U.Comp) (x) (hx : x ∈ (U.X k).dom) :
    ∃ f ∈ s, rdU U f k x ≠ 0 := by sorry
