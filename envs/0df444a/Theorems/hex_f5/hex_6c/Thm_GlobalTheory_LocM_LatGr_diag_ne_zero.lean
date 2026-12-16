-- Prove2me | Theorems.hex_f5.hex_6c.Thm_GlobalTheory_LocM_LatGr_diag_ne_zero
-- name    : GlobalTheory.LocM.LatGr.diag_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:15:25.333246+00:00
-- url     : https://prove2.me/theorems/f56c87d5-9be9-5e11-b0b9-366e07b894b0
-- title:
--   Lat Gr: diag ne zero
-- statement:
--   The Lat Gr construction uses the diag ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean#L43-L50

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_NormUnBor_diag_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatGr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}

theorem GlobalTheory.LocM.LatGr.diag_ne_zero {k M : Type} [Field k] [AddCommGroup M] [Module k M] {m : ℕ} {p q : Fin m → M}
    {d : Fin m → k} (hd : Diag p q d) (hp : LinearIndependent k p) (hq : LinearIndependent k q) (a : Fin m) :
    d a ≠ 0 := by sorry
