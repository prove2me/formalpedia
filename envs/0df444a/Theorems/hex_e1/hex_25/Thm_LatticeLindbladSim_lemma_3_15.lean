-- Prove2me | Theorems.hex_e1.hex_25.Thm_LatticeLindbladSim_lemma_3_15
-- name    : LatticeLindbladSim.lemma_3_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:38.129686+00:00
-- url     : https://prove2.me/theorems/e1253bfc-825e-5a67-99e1-c83a95434550
-- title:
--   Lemma 3.15 — compressed simulation of a truncated collision model with poly(K, n_c, log 1/δ, log 1/ε) gates
-- statement:
--   Fix $d$, the locality $\kappa$ and the number of groups $p$. There are constants $C>0$ and $k$ such that in the setting of Section 3.5.2 ($\kappa$-local terms), for every cutoff $n_c\ge1$ (p. 18), all $n_c^{in},n_c^{out}\le n_c$, $0<\varepsilon<1$ and $\varepsilon_c\ge0$ with $\|(I-\Pi^{\le n_c^{out}})\hat U\Pi^{\le n_c^{in}}\|\le\varepsilon_c$, $n_ct_0Kp\le1$ and $\delta\le\varepsilon/(6K^2t_0)$, some circuit of at most $C(2+K+n_c+\log(2/\delta)+\log(2/\varepsilon))^k$ arbitrary one- and two-register gates on the $n$ system qudits, the excitation-location register of $S^{\le n_c}$ (Definition 3.14; $p(n_c\lceil\log_2(KT_0)\rceil+\lceil\log_2(n_c+1)\rceil)$ qubits) and at most $C(2+K+n_c+\log(2/\delta)+\log(2/\varepsilon))^k$ workspace qubits has a unitary $V$ with $\|\Pi^{\le n_c^{out}}(\langle0|_wV|0\rangle_w)\Pi^{\le n_c^{in}}-\Pi^{\le n_c^{out}}\hat U\Pi^{\le n_c^{in}}\|\le\varepsilon+C\varepsilon_c$ (projectors and $\hat U$ transported to the excitation-location representation).
--
--   Differences from the source:
--   - reading: ‖V − Π^{≤n_c^out} Û Π^{≤n_c^in}‖ ≤ ε + O(ε_c) for a unitary V → ‖Π^{≤n_c^out}(⟨0|_w V|0⟩_w)Π^{≤n_c^in} − Π^{≤n_c^out}ÛΠ^{≤n_c^in}‖ ≤ ε + Cε_c (compression to the workspace-|0⟩ block and the excitation subspaces); reason: a unitary cannot be close to an operator that vanishes off Π^{≤n_c^in}; the proof (Lemma F.1) bounds exactly this compression
--   - reading: O(·), poly(·), polylog(·) in Lemma 3.15 → ∃ constants C > 0 and k ∈ ℕ (depending only on d, the locality κ and p), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - reading: 'single and two-site gates' (Section 3.5) → arbitrary unitaries on one register or on two distinct registers (qudits or qubits), no locality constraint; reason: Section 3.5 counts gates without locality; locality is restored in the proof of Theorem 2.1
--   - encoding: S^{≤n_c} and Û on H_S ⊗ (ℂ²)^{⊗KT₀} → bit registers of Definition 3.14 (exEnc); Û and Π^{≤m} transported through ex; reason: ex is injective on B^{≤n_c}
-- source:
--   arXiv:2609.36203v1, Lemma 3.15, p. 19

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma 3.15** (arXiv:2609.36203v1, p. 19), compressed simulation of a collision model. Fix
the local dimension `d`, the locality `κ` and the number of groups `p`. There are constants `C`, `k`
such that in the setting of Section 3.5.2, for every cutoff `n_c ≥ 1` (p. 18) and all `n_c^in, n_c^out ≤ n_c`, `0 < ε < 1` and
`ε_c ≥ 0` with `‖(I − Π^{≤n_c^out}) Û Π^{≤n_c^in}‖ ≤ ε_c`, `n_c t₀ K p ≤ 1` and `δ ≤ ε/(6K²t₀)`, some circuit of
at most `C(2 + K + n_c + log(2/δ) + log(2/ε))^k` arbitrary one- and two-register gates on the `n` system
qudits, the excitation-location register of `S^{≤n_c}` (Definition 3.14, `p(n_c⌈log₂(KT₀)⌉ + ⌈log₂(n_c+1)⌉)`
qubits) and at most `C(2 + K + n_c + log(2/δ) + log(2/ε))^k` workspace qubits has a unitary `V` with
`‖Π^{≤n_c^out} (⟨0|_w V |0⟩_w) Π^{≤n_c^in} − Π^{≤n_c^out} Û Π^{≤n_c^in}‖ ≤ ε + C ε_c` (projectors and `Û`
transported to the excitation-location representation). -/
theorem lemma_3_15 (d κ p : ℕ) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∃ k : ℕ,
      ∀ (n : ℕ) (C : CollSetting n d), C.Admissible → C.Local κ → C.p = p →
      ∀ (nc ncin ncout : ℕ) (ε εc : ℝ), 1 ≤ nc → ncin ≤ nc → ncout ≤ nc → 0 < ε → ε < 1 → 0 ≤ εc →
        opNorm ((1 - C.projB ncout) * C.hatU * C.projB ncin) ≤ εc →
        (nc : ℝ) * C.t0 * C.K * C.p ≤ 1 →
        C.δ ≤ ε / (6 * (C.K : ℝ) ^ 2 * C.t0) →
        let R0 := Fin n ⊕ ExReg C nc
        let dims0 : R0 → ℕ := Sum.elim (fun _ => d) (fun _ => 2)
        ∃ (w : ℕ) (c : GCirc (R0 ⊕ Fin w) (withAnc dims0 w)),
          (c.gateCount : ℝ) ≤
            Cc * (2 + C.K + nc + Real.log (2 / C.δ) + Real.log (2 / ε)) ^ k ∧
          (w : ℝ) ≤ Cc * (2 + C.K + nc + Real.log (2 / C.δ) + Real.log (2 / ε)) ^ k ∧
          let sysOf (x : RCfg dims0) : Sys n d := fun i => x (.inl i)
          let isEnc (x : RCfg dims0) (a : C.Cfg) : Prop :=
            C.InB nc a ∧ ∀ q, x (.inr q) = exEnc C nc a q
          let Uenc : Op (RCfg dims0) := fun x y =>
            ∑ a : C.Cfg, ∑ b : C.Cfg,
              if isEnc x a ∧ isEnc y b then C.hatU (sysOf x, a) (sysOf y, b) else 0
          let Pm (m : ℕ) : Op (RCfg dims0) :=
            Matrix.diagonal fun x => if ∃ a, isEnc x a ∧ C.InB m a then 1 else 0
          opNorm (Pm ncout * blockOf c.unitary * Pm ncin - Pm ncout * Uenc * Pm ncin) ≤
            ε + Cc * εc := by sorry

end LatticeLindbladSim
