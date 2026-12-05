-- Prove2me | solution 1 for Nonadditivity.Channels.KrausChannel.holevo_tensor_superadditive
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:08:23.073642+00:00
-- url     : https://prove2.me/submissions/f2a0bbf3-ccc0-47fe-aac1-f9ab2801eb4a

import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_92.hex_dc.Thm_Nonadditivity_Channels_KrausChannel_productEnsemble_information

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

theorem solution [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) :
    T.holevo + S.holevo ≤ (T.tensor S).holevo := by
  have hT : (Set.range fun e : StateEnsembles.Ensemble T.outputs => e.information).Nonempty := by
    obtain ⟨ρ, hρ⟩ := T.outputs_nonempty
    exact ⟨_, StateEnsembles.singleton ρ hρ, rfl⟩
  have hS : (Set.range fun e : StateEnsembles.Ensemble S.outputs => e.information).Nonempty := by
    obtain ⟨ρ, hρ⟩ := S.outputs_nonempty
    exact ⟨_, StateEnsembles.singleton ρ hρ, rfl⟩
  apply (le_sub_iff_add_le).mp
  apply csSup_le hT
  rintro _ ⟨e, rfl⟩
  apply (le_sub_iff_add_le).mpr
  rw [add_comm]
  apply (le_sub_iff_add_le).mp
  apply csSup_le hS
  rintro _ ⟨f, rfl⟩
  apply (le_sub_iff_add_le).mpr
  rw [add_comm, ← productEnsemble_information T S e f]
  exact le_csSup (StateEnsembles.information_bddAbove _) ⟨_, rfl⟩
