-- Prove2me | Theorems.hex_ef.hex_6e.Thm_GlobalTheory_GaugeBoundedDenom_dpolyOf_monomial_one
-- name    : GlobalTheory.GaugeBoundedDenom.dpolyOf_monomial_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:58:01.178715+00:00
-- url     : https://prove2.me/theorems/ef6e515d-9aa1-5329-ab39-7b06a95fec51
-- title:
--   Gauge Bounded Denom: dpoly Of monomial one
-- statement:
--   The Gauge Bounded Denom construction uses the dpoly Of monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L154-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L154-L163

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_55.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SigCancel
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartCanonGaugeCongr
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSymmBalancedCongrOfSeparability
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
import Definitions.hex_e8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinearLogFormEvalZeroRightEqZero
import Definitions.hex_cd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCanonGaugeNabValBoundedDenom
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
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeBoundedDenom

theorem GlobalTheory.GaugeBoundedDenom.dpolyOf_monomial_one {k : Type} [CommRing k] {d : ℕ} (F : Fin d → PS k 2 d) {ι : Type} [Fintype ι]
    (u : ι → Fin d → k) (mo : ι →₀ ℕ) (g : PS k 1 d) :
    DpolyOf F u (MvPolynomial.monomial mo (1 : k)) g = DmonOf F u mo g := by sorry
