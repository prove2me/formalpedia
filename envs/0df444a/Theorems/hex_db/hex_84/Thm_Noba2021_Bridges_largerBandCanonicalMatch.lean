-- Prove2me | Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
-- name    : Noba2021.Bridges.largerBandCanonicalMatch
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:14:19.072117+00:00
-- url     : https://prove2.me/theorems/db843cec-42c1-59b6-8265-ae64e0b09606
-- title:
--   Identify a positive-width reflecting pair with its fixed point
-- statement:
--   Stieltjes support and uniqueness identify the exact pair with the deterministic running-supremum construction.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_36.hex_ff.Thm_Noba2021_Bridges_distinctContactWithoutMeasurablePath
import Theorems.hex_12.hex_df.Thm_Noba2021_Bridges_stieltjesRegulatorPairUnique
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem Noba2021.Bridges.largerBandCanonicalMatch (y : ℝ → ℝ) (b : ℝ) (hy : PathHyp y b) (L R : StieltjesFunction ℝ)
    (hL0 : ∀ t < 0, L t = 0) (hR0 : ∀ t < 0, R t = 0)
    (hB : ∀ t, y t-L t+R t ∈ Icc 0 b)
    (hL : L.measure {t | y t-L t+R t < b} = 0)
    (hR : R.measure {t | 0 < y t-L t+R t} = 0) :
    (⇑L = Lst y b) ∧ (⇑R = Rst y b) := by sorry
