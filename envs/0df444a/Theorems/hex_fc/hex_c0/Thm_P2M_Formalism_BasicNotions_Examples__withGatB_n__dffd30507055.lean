-- Prove2me | Theorems.hex_fc.hex_c0.Thm_P2M_Formalism_BasicNotions_Examples__withGatB_n__dffd30507055
-- name    : P2M_Formalism_BasicNotions_Examples__withGatB_n__dffd30507055
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:57:59.471472+00:00
-- url     : https://prove2.me/theorems/fcc09a24-6b5d-4657-a055-d6d276ce816d
-- title:
--   P2 M Formalism Basic Notions Examples  with Gat B n  dffd30507055: P2 M Formalism Basic Notions Examples  with Gat B n  dffd30507055
-- statement:
--   The P2 M Formalism Basic Notions Examples  with Gat B n  dffd30507055 construction uses the P2 M Formalism Basic Notions Examples  with Gat B n  dffd30507055 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L86-L88

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
variable (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (rOf : D.what₂.Word → ℕ → ℕ)
  (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))

theorem P2M_Formalism_BasicNotions_Examples__withGatB_n__dffd30507055 (v) :
    ((withGatB D h0 rOf B).gat u w h).P.n' v = addOrderOf (hP D (D.what₂.places.resChar w)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«withGatB_n'» := P2M_Formalism_BasicNotions_Examples__withGatB_n__dffd30507055
