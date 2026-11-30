-- Prove2me | Theorems.hex_df.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__withGat_n__dff5d91c9fd7
-- name    : P2M_Formalism_BasicNotions_Examples__withGat_n__dff5d91c9fd7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:56:41.327077+00:00
-- url     : https://prove2.me/theorems/dfb8301f-d8a4-4020-a83a-b2ee0d11417c
-- title:
--   P2 M Formalism Basic Notions Examples  with Gat n  dff5d91c9fd7: P2 M Formalism Basic Notions Examples  with Gat n  dff5d91c9fd7
-- statement:
--   The P2 M Formalism Basic Notions Examples  with Gat n  dff5d91c9fd7 construction uses the P2 M Formalism Basic Notions Examples  with Gat n  dff5d91c9fd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L313-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L313-L314

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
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
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))

theorem P2M_Formalism_BasicNotions_Examples__withGat_n__dff5d91c9fd7 (u w h v) :
    ((withGat D h0 rOf bs).gat u w h).P.n' v = orderOf (gPsi (H := D.host) (served_of h)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«withGat_n'» := P2M_Formalism_BasicNotions_Examples__withGat_n__dff5d91c9fd7
