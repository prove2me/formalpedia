-- Prove2me | Theorems.hex_f6.hex_af.Thm_P2M_GlobalTheory_HodgeCoh_isIso___app_0242f1fb4d0e
-- name    : P2M_GlobalTheory_HodgeCoh_isIso___app_0242f1fb4d0e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:50.357602+00:00
-- url     : https://prove2.me/theorems/f6af24ea-1a0a-588c-b404-528fe7dc2398
-- title:
--   P2 M Global Theory Hodge Coh is Iso   app 0242f1fb4d0e: P2 M Global Theory Hodge Coh is Iso   app 0242f1fb4d0e
-- statement:
--   The P2 M Global Theory Hodge Coh is Iso   app 0242f1fb4d0e construction uses the P2 M Global Theory Hodge Coh is Iso   app 0242f1fb4d0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L18-L22

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem P2M_GlobalTheory_HodgeCoh_isIso___app_0242f1fb4d0e {X : Scheme.{0}} (V U : X.Opens) (h : U ≤ V) : IsIso (V.ι.app U) := by sorry

alias «GlobalTheory».«HodgeCoh».«isIso_ι_app» := P2M_GlobalTheory_HodgeCoh_isIso___app_0242f1fb4d0e
