-- Prove2me | Theorems.hex_e8.hex_fd.Thm_Gleason_mem_parallelValues
-- name    : Gleason.mem_parallelValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:07:50.578938+00:00
-- url     : https://prove2.me/theorems/e8fd2ae3-a15d-531c-bb00-b0ad6e7868f3
-- title:
--   Gleason: mem parallel Values
-- statement:
--   The Gleason construction uses the mem parallel Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L297-L299
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L297-L299

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}

theorem Gleason.mem_parallelValues {s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    f s ∈ parallelValues p f (latitude p s) := by sorry
