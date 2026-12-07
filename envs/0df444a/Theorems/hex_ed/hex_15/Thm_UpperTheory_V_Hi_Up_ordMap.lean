-- Prove2me | Theorems.hex_ed.hex_15.Thm_UpperTheory_V_Hi_Up_ordMap
-- name    : UpperTheory.V.Hi.Up.ordMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:09.121259+00:00
-- url     : https://prove2.me/theorems/ed15b6ab-e65e-5539-9cb3-4b81ad92d240
-- title:
--   Up: ord Map
-- statement:
--   The Up construction uses the ord Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L210-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L210-L219

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem UpperTheory.V.Hi.Up.ordMap {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (π : Representation ℂ (GL (Fin n) k) M) (π' : Representation ℂ (GL (Fin n) k) M') (f : M →ₗ[ℂ] M')
    (hf : ∀ g v, f (π g v) = π' g (f v)) (c : ℕ) (φ : (glIwa k n).T →* ℂˣ) (μ : ℕ → ℂ) (v : M)
    (hv : v ∈ ordC π c φ μ) : f v ∈ ordC π' c φ μ := by sorry
