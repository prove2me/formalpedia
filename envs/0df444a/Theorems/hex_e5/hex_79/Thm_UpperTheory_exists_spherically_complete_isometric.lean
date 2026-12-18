-- Prove2me | Theorems.hex_e5.hex_79.Thm_UpperTheory_exists_spherically_complete_isometric
-- name    : UpperTheory.exists_spherically_complete_isometric
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:49:31.385941+00:00
-- url     : https://prove2.me/theorems/e5797f56-84b6-5b2e-8ea7-5d6df3b6b353
-- title:
--   Upper Theory: exists spherically complete isometric
-- statement:
--   The Upper Theory construction uses the exists spherically complete isometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSphericallyCompleteIsometric.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSphericallyCompleteIsometric.lean#L22-L28

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
import Definitions.hex_b8.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSphericallyCompleteIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.exists_spherically_complete_isometric :
    ∀ (p : ℕ) [Fact p.Prime], ∃ (C : Formalism.MainNotions.DIV.Cons.SCF p) (j : ℂ_[p] ≃+* ↥C.S), ∀ a, ‖j a‖ = ‖a‖ := by sorry
