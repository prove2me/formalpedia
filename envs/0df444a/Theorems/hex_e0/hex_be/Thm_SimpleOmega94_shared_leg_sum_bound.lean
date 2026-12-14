-- Prove2me | Theorems.hex_e0.hex_be.Thm_SimpleOmega94_shared_leg_sum_bound
-- name    : SimpleOmega94.shared_leg_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:04:32.221238+00:00
-- url     : https://prove2.me/theorems/e0be2840-08d4-595c-8946-d782873408b8
-- title:
--   Shared-leg direct sum bound for Strassen spectral points
-- statement:
--   Let $K$ be an infinite field, let $\varphi$ be a point in Strassen's asymptotic spectrum of order-$3$ tensors over $K$ with positive wire exponent $d := \theta_3(\varphi) > 0$ between modes $1$ and $2$, and let $T_1 \in V_0 \otimes V_{1,1} \otimes V_{2,1}$ and $T_2 \in V_0 \otimes V_{1,2} \otimes V_{2,2}$ be two order-$3$ tensors sharing mode $0$. Forming their direct sum $T_1 \oplus_{1,2} T_2 \in V_0 \otimes (V_{1,1} \oplus V_{1,2}) \otimes (V_{2,1} \oplus V_{2,2})$ on the separated modes $1$ and $2$ satisfies
--
--   $$
--   \varphi(T_1)^{1/d} + \varphi(T_2)^{1/d} \le \varphi(T_1 \oplus_{1,2} T_2)^{1/d}.
--   $$
--
--   This is the binary shared-leg sum bound (Lemma 2.1), which powers both concavity and the three-block tripling inequality for univariate polynomial multiplication profiles.
-- source:
--   Self-contained proof of ω = 9/4, Section 2, Lemma 2.1 (Sums with shared legs)

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul

set_option autoImplicit false

universe u

open PiTensorProduct

namespace SimpleOmega94

theorem shared_leg_sum_bound {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ)
    {V0 V1₁ V2₁ V1₂ V2₂ : Type u}
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1₁] [Module K V1₁] [Module.Finite K V1₁]
    [AddCommGroup V2₁] [Module K V2₁] [Module.Finite K V2₁]
    [AddCommGroup V1₂] [Module K V1₂] [Module.Finite K V1₂]
    [AddCommGroup V2₂] [Module K V2₂] [Module.Finite K V2₂]
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) :
    (φ (MME.TensorQ.toQ (mkObj K V0 V1₁ V2₁ t₁))) ^ (((MME.mmTensorData K).θ₃ φ)⁻¹) +
    (φ (MME.TensorQ.toQ (mkObj K V0 V1₂ V2₂ t₂))) ^ (((MME.mmTensorData K).θ₃ φ)⁻¹) ≤
    (φ (MME.TensorQ.toQ (shared0Add t₁ t₂))) ^ (((MME.mmTensorData K).θ₃ φ)⁻¹) := by
  sorry

end SimpleOmega94
