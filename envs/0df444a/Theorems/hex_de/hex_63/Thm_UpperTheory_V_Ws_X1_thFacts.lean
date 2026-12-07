-- Prove2me | Theorems.hex_de.hex_63.Thm_UpperTheory_V_Ws_X1_thFacts
-- name    : UpperTheory.V.Ws.X1.thFacts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:34.647483+00:00
-- url     : https://prove2.me/theorems/de63f064-3885-5f09-8028-a8e6a4669ce3
-- title:
--   X1: th Facts
-- statement:
--   The X1 construction uses the th Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/ThFacts.lean#L295-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/ThFacts.lean#L295-L303

import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Mathlib.NumberTheory.Multiplicity
import Definitions.hex_44.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ThFacts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.X1.thFacts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), T.Fit → T.Deep → (∀ g ∈ (T.fr ∅).N, (T.fr ∅).ν g = 1) ∧ (∀ v, ∀ s ∈ (T.fr ∅).Mu v, (T.fr ∅).ν s = 1) ∧ (∀ g : G T.F Ω, IsCC g → g * g = 1 ∧ (T.fr ∅).ν g = -1) ∧ ∀ (k : Type) [Field k] [CharP k l] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) → ∀ w, ∃ g, a ((T.fr ∅).rt w g) ≠ (GC.cycF T.F Ω l k g : k) := by sorry
