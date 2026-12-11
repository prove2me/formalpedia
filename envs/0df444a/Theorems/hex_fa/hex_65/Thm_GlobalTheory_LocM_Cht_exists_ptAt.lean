-- Prove2me | Theorems.hex_fa.hex_65.Thm_GlobalTheory_LocM_Cht_exists_ptAt
-- name    : GlobalTheory.LocM.Cht.exists_ptAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:01:18.840986+00:00
-- url     : https://prove2.me/theorems/fa658b8f-8c2e-5c9e-aa63-000a4e4f4f51
-- title:
--   Cht: exists pt At
-- statement:
--   The Cht construction uses the exists pt At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartExtensionHolds.lean#L59-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartExtensionHolds.lean#L59-L74

import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}

theorem GlobalTheory.LocM.Cht.exists_ptAt {i₀ : Idx H p} (Z : Mdl Y i₀) (C : SCF p) (z : Sp ↥(intO ↥C.S) ⟶ Z.X)
    (hz : Set.range (spMap (intO ↥C.S).subtype ≫ z) ⊆ Z.opn) : ∃ y : PtAt Z C, y.z = z := by sorry
