-- Prove2me | Theorems.hex_fe.hex_b6.Thm_PositivityTheory_HtPt_Ca_cc_dd_ev
-- name    : PositivityTheory.HtPt.Ca.cc_dd_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:11:47.850062+00:00
-- url     : https://prove2.me/theorems/feb689f7-4462-4825-8c05-b9ede20628ae
-- title:
--   Ca: cc dd ev
-- statement:
--   The Ca construction uses the cc dd ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L192-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L192-L200

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}

theorem PositivityTheory.HtPt.Ca.cc_dd_ev {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) (s t : Fin n × Fin d) (f : PS R m d)
    (hf : ∀ p, constantCoeff (pderiv R p f) = 0) :
    constantCoeff (pderiv R s (pderiv R t (ev a f))) =
      ∑ p : Fin m × Fin d, (∑ q : Fin m × Fin d, constantCoeff (pderiv R q (pderiv R p f)) *
        constantCoeff (pderiv R s (a q.1 q.2))) * constantCoeff (pderiv R t (a p.1 p.2)) := by sorry
