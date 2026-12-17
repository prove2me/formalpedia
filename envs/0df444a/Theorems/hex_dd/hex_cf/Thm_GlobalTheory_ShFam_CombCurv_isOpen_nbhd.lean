-- Prove2me | Theorems.hex_dd.hex_cf.Thm_GlobalTheory_ShFam_CombCurv_isOpen_nbhd
-- name    : GlobalTheory.ShFam.CombCurv.isOpen_nbhd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:23.500623+00:00
-- url     : https://prove2.me/theorems/ddcfb7c3-ee51-5319-889e-315db49d7736
-- title:
--   Comb Curv: is Open nbhd
-- statement:
--   The Comb Curv construction uses the is Open nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombSmoothCurv.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombSmoothCurv.lean#L54-L55

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CombCurv
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {ι : Type} [Fintype ι]
  (ρ : ι → Adl (cxSt F) Y) (t : ι → ℚ) (g : ∀ σ, Pts Y σ → ℝ) (σ : F →+* ℂ)

theorem GlobalTheory.ShFam.CombCurv.isOpen_nbhd (y₀ : Pts Y σ) : IsOpen (nbhd ρ σ y₀) := by sorry
