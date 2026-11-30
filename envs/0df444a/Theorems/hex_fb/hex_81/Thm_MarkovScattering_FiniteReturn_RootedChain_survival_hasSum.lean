-- Prove2me | Theorems.hex_fb.hex_81.Thm_MarkovScattering_FiniteReturn_RootedChain_survival_hasSum
-- name    : MarkovScattering.FiniteReturn.RootedChain.survival_hasSum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:18:48.538208+00:00
-- url     : https://prove2.me/theorems/fb81838b-a7fb-4641-b30e-d9b3f181c0ec
-- title:
--   Sum of survival probabilities in a finite rooted chain
-- statement:
--   For a rooted finite stochastic chain with positive stationary weights and positive reachability of the root, the sum of the probabilities of surviving without positive return through each time n≥0 is total stationary weight divided by root weight.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FirstReturn.lean#L44-L50

import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)

theorem MarkovScattering.FiniteReturn.RootedChain.survival_hasSum :
    HasSum (survival M.P M.root) ((∑ x, M.mass x) / M.mass M.root) := by sorry
