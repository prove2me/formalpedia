-- Prove2me | Theorems.hex_df.hex_da.Thm_GlobalTheory_CompanionTheory_Ggeo_ext_frame_of_quotient_kernel
-- name    : GlobalTheory.CompanionTheory.Ggeo.ext_frame_of_quotient_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:28.88771+00:00
-- url     : https://prove2.me/theorems/dfda6ddb-7281-4bec-a668-120fe42b6034
-- title:
--   Ggeo: ext frame of quotient kernel
-- statement:
--   The Ggeo construction uses the ext frame of quotient kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExtFrameOfQuotientKernel.lean#L5-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExtFrameOfQuotientKernel.lean#L5-L107

import Mathlib
import Definitions.hex_5a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExtFrameOfQuotientKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.ext_frame_of_quotient_kernel (Ω M V : Type) [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup V] [Module Ω V] (R : Subring Ω) (H : Submodule R M) (π : M →ₗ[Ω] V) (p q : ℕ)
    (u : Fin (p + q) → M) (v : Fin p → V) (P : Matrix (Fin p) (Fin p) Ω)
    (C : Matrix (Fin q) (Fin q) Ω)
    (hu : LinearIndependent Ω u) (hv : LinearIndependent Ω v)
    (hHu : ∀ y ∈ H, y ∈ Submodule.span Ω (Set.range u))
    (hπ1 : ∀ i, π (u (Fin.castAdd q i)) = v i) (hπ2 : ∀ j, π (u (Fin.natAdd p j)) = 0)
    (hP : P.det ≠ 0) (hC : C.det ≠ 0)
    (hmap : H.map (π.restrictScalars R) = Submodule.span R (Set.range fun i => ∑ j, P i j • v j))
    (hCH : ∀ j, ∑ k, C j k • u (Fin.natAdd p k) ∈ H)
    (hker : ∀ y ∈ H, π y = 0 →
      y ∈ Submodule.span R (Set.range fun j => ∑ k, C j k • u (Fin.natAdd p k))) :
    ∃ A : Matrix (Fin (p + q)) (Fin (p + q)) Ω, A.det = P.det * C.det ∧
      LinearIndependent Ω (fun i => ∑ j, A i j • u j) ∧
      H = Submodule.span R (Set.range fun i => ∑ j, A i j • u j) := by sorry
