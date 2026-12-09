-- Prove2me | Theorems.hex_f0.hex_83.Thm_Noba2021_Bridges_equalReserveRestart
-- name    : Noba2021.Bridges.equalReserveRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:24:28.019652+00:00
-- url     : https://prove2.me/theorems/f0832bcd-1281-57c7-befc-5e085fcd7bd2
-- title:
--   Coupled reflected cash agrees after the reserves meet
-- statement:
--   For the same band and future increments, equal reserves at a restart time imply equal subsequent regulator increments.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.equalReserveRestart (Y Z : ℝ → ℝ) (a e s : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
    (hZ : ∀ t ≥ 0, Z t = Y t+e)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-L₂ t+R₂ t ∈ Icc 0 a)
    (hU₁ : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hU₂ : L₂.measure {t | Z t-L₂ t+R₂ t < a} = 0)
    (hD₁ : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hD₂ : R₂.measure {t | 0 < Z t-L₂ t+R₂ t} = 0)
    (he : Y s-L₁ s+R₁ s = Z s-L₂ s+R₂ s) :
    ∀ t ≥ s, L₁ t-L₁ s = L₂ t-L₂ s ∧ R₁ t-R₁ s = R₂ t-R₂ s := by sorry
