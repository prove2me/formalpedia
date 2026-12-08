-- Prove2me | Theorems.hex_f9.hex_e2.Thm_TomamichelThesis_UCR_corollary_7_4
-- name    : TomamichelThesis.UCR.corollary_7_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:36:30.555823+00:00
-- url     : https://prove2.me/theorems/f9e28c87-8fb8-529e-85bd-c08a6db4eede
-- title:
--   Corollary 7.4 — H^ε_min(Z|ΘB) + H^ε_max(Z|ΘC) ≥ log 1/c_f with the basis choice modelled explicitly (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon\ge0$ and $\rho_{\Theta ABC}=\sum_\vartheta|\vartheta\rangle\langle\vartheta|_\Theta\otimes\rho^\vartheta_{ABC}\in\mathcal S_\le(\mathcal H_{\Theta ABC})$ be classical on $\Theta$, with $\varepsilon<\sqrt{\operatorname{tr}\rho}$. Let $\{\mathcal Z^\vartheta=\{L^\vartheta_z\}_z\}_\vartheta$ be POVMs on $\mathcal H_A$ with a common outcome set and $f:\Theta\to\Theta$ a bijection with $\rho^\vartheta_{ABC}=\rho^{f(\vartheta)}_{ABC}$ for all $\vartheta$. Then the post-measurement state (7.35) of the POVM (7.34), $\rho_{\Theta ZBC}=\sum_{\vartheta,z}|\vartheta\rangle\langle\vartheta|\otimes|z\rangle\langle z|\otimes\operatorname{tr}_A(\sqrt{L^\vartheta_z}\rho^\vartheta_{ABC}\sqrt{L^\vartheta_z})$, satisfies
--   $$H^\varepsilon_{\min}(Z|\Theta B)_\rho+H^\varepsilon_{\max}(Z|\Theta C)_\rho\ge\log\frac1{c_f},\qquad c_f=\max_\vartheta c(\mathcal Z^\vartheta,\mathcal Z^{f(\vartheta)}).$$
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of Chapter 7 (e.g. (7.22), p. 115) uses this reading. Excludes nothing
--   - encoding: $\varepsilon\ge0$ → `0 ≤ ε` and `ε < √(tr ρ_ΘABC)`; reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: a state classical on $\Theta$, $\rho_{\Theta ABC}=\sum_\vartheta|\vartheta\rangle\langle\vartheta|\otimes\rho^\vartheta_{ABC}\in\mathcal S_\le$ → a family `ρθ : θ → Matrix ((a × b) × c) ((a × b) × c) ℂ` with `IsSubnormalized (cqState ρθ)`; reason: every operator classical on $\Theta$ is of this form; same instances
--   - encoding: $\max_\vartheta$ in $c_f$ and $\max_{x,y}$ in $c$ → iterated real `⨆` over finite types; reason: finite nonempty index sets; the supremum is the maximum
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Corollary 7.4, p. 119

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements
import Definitions.hex_12.hex_b0.Def_TomamichelThesis_UCR_BasisChoice

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Corollary 7.4**, arXiv:1203.2142v2, p. 119. Let `ε ≥ 0` and
`ρ_ΘABC = ∑_ϑ |ϑ⟩⟨ϑ|_Θ ⊗ ρ^ϑ_ABC ∈ S≤(H_ΘABC)` be classical on `Θ` (with `ε < √tr ρ`), let
`{Z^ϑ = {L^ϑ_z}_z}` be POVMs on `H_A` with a common outcome set and `f : Θ → Θ` bijective with
`ρ^ϑ_ABC = ρ^{f(ϑ)}_ABC`. Then the post-measurement state (7.35) of the POVM (7.34) satisfies
`H^ε_min(Z|ΘB)_ρ + H^ε_max(Z|ΘC)_ρ ≥ log 1/c_f`, `c_f = max_ϑ c(Z^ϑ, Z^{f(ϑ)})`. -/
theorem corollary_7_4 {a b c θ z : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype θ] [Fintype z]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq θ] [DecidableEq z]
    (ε : ℝ) (hε : 0 ≤ ε) (ρθ : θ → Matrix ((a × b) × c) ((a × b) × c) ℂ)
    (hρ : TomamichelThesis.MinMax.IsSubnormalized (cqState ρθ)) (hερ : ε < Real.sqrt (cqState ρθ).trace.re)
    (L : θ → z → Matrix a a ℂ) (hL : ∀ t, IsPOVM (L t))
    (f : θ → θ) (hf : Function.Bijective f) (hρf : ∀ t, ρθ t = ρθ (f t)) :
    smoothHmin ε (basisZΘB L ρθ) + smoothHmax ε (basisZΘC L ρθ) ≥
      Real.logb 2 (1 / ⨆ t, overlap (L t) (L (f t))) := by sorry

end TomamichelThesis.UCR
