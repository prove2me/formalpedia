-- Prove2me | Theorems.hex_65.hex_2b.Thm_Nonadditivity_Channels_KrausChannel_holevo_tensor_superadditive
-- name    : Nonadditivity.Channels.KrausChannel.holevo_tensor_superadditive
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:39.85051+00:00
-- url     : https://prove2.me/theorems/652b53ef-c917-5e27-8ba1-7f21e1d4c0b4
-- title:
--   Holevo information is superadditive for arbitrary actual finite channels
-- statement:
--   Holevo information is superadditive for arbitrary actual finite channels.
-- source:
--   https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/HolevoTensorSuperadditivity.lean#L184-L204

import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_53.hex_d4.Def_Nonadditivity_HolevoBits
import Definitions.hex_44.hex_8d.Def_Nonadditivity_HolevoTensorSuperadditivity
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_df.hex_07.Def_Nonadditivity_Scalar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_44.hex_b7.Def_Nonadditivity_Qualitative

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-! # Holevo superadditivity for genuine tensor-product channels

Product ensembles give the information sum, using the proved entropy identity
for actual product density matrices. No entropy or Holevo additivity premise is
used. Basis changes and Kraus relabeling preserve the Holevo supremum.
-/



open Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace Nonadditivity.StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]



















end Nonadditivity.StateEnsembles

open Nonadditivity
open Nonadditivity.Channels
open Nonadditivity.Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem Nonadditivity.Channels.KrausChannel.holevo_tensor_superadditive [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) :
    T.holevo + S.holevo ≤ (T.tensor S).holevo := by sorry
