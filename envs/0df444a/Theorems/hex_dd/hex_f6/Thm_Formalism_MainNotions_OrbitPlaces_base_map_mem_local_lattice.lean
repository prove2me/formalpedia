-- Prove2me | Theorems.hex_dd.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_base_map_mem_local_lattice
-- name    : Formalism.MainNotions.OrbitPlaces.base_map_mem_local_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:02.705339+00:00
-- url     : https://prove2.me/theorems/ddf6fbf8-c79b-5f66-81f5-140fc9b4b10a
-- title:
--   Orbit Places: base map mem local lattice
-- statement:
--   The Orbit Places construction uses the base map mem local lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L795-L804
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L795-L804

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}

theorem Formalism.MainNotions.OrbitPlaces.base_map_mem_local_lattice (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V)
    (hx2 : x ∈ locW D.what₂.places w ((D.fm u).lat 0).L) : T.e0 u μ x ∈ locW D.what₂.places w ((T.fm u μ).lat 0).L := by sorry
