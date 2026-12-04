-- Prove2me | Theorems.hex_eb.hex_71.Thm_Formalism_L2_Geo_vanish_transport
-- name    : Formalism.L2.Geo.vanish_transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:42.587244+00:00
-- url     : https://prove2.me/theorems/eb71d667-6130-52d5-9f3c-be76fa70ed4b
-- title:
--   Geo: vanish transport
-- statement:
--   The Geo construction uses the vanish transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L46-L53

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}

theorem Formalism.L2.Geo.vanish_transport (G : DV.Geo D.what₂.LL) {Y Y' : G.Var} (hY : Y = Y') {Δ : G.Dv Y} {Δ' : G.Dv Y'}
    (hΔ : HEq Δ Δ') {Z : G.Cl Y} {Z' : G.Cl Y'} (hZ : HEq Z Z') {f : G.Fn Y} (hf : G.vanishOn Y Δ f Z)
    {f' : G.Fn Y'} (hff : HEq f f') : G.vanishOn Y' Δ' f' Z' := by sorry
