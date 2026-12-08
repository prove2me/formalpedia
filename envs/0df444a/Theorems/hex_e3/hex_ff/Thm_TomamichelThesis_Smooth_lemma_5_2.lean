-- Prove2me | Theorems.hex_e3.hex_ff.Thm_TomamichelThesis_Smooth_lemma_5_2
-- name    : TomamichelThesis.Smooth.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:24:50.555853+00:00
-- url     : https://prove2.me/theorems/e3ffd8bb-02d9-53d7-a0f4-a6f807d1e3aa
-- title:
--   Lemma 5.2 — normalized optimizers for H^ε_min (embedding A) and H^ε_max (embedding A and B) of a normalized state (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\rho\in\mathcal S_=(\mathcal H_{AB})$ and $0\le\varepsilon<1$. Then:
--
--   1. there exist a finite-dimensional $\mathcal H_{A'}$, an embedding (isometry) $V:\mathcal H_A\to\mathcal H_{A'}$ and a normalized state $\hat\rho_{A'B}\in B^\varepsilon(\rho_{A'B})$, where $\rho_{A'B}=(V\otimes1_B)\rho_{AB}(V\otimes1_B)^\dagger$, such that $H_{\min}(A'|B)_{\hat\rho}=H^\varepsilon_{\min}(A|B)_\rho$;
--   2. there exist finite-dimensional $\mathcal H_{A'}$, $\mathcal H_{B'}$, embeddings $U:\mathcal H_A\to\mathcal H_{A'}$, $W:\mathcal H_B\to\mathcal H_{B'}$ and a normalized state $\hat\rho_{A'B'}\in B^\varepsilon(\rho_{A'B'})$, where $\rho_{A'B'}=(U\otimes W)\rho_{AB}(U\otimes W)^\dagger$, such that $H_{\max}(A'|B')_{\hat\rho}=H^\varepsilon_{\max}(A|B)_\rho$.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of the chapter (e.g. Theorem 5.7, p. 79) uses this reading. Excludes nothing
--   - reading: second clause: 'a state $\hat\rho_{A'B'}\in B^\varepsilon(\rho_{A'B'})$' (normalization not repeated) → `IsNormalized ρhat` in the second clause too; reason: the paragraph introducing the lemma (p. 75, PDF 81) announces normalized optimal states for both entropies ('if ρ is normalized, we can always find normalized optimal states if we embed the systems A and B …; for the max-entropy, the result follows from the duality'), and the proof obtains the max optimizer by duality from the normalized min optimizer
--   - encoding: $\varepsilon$ not stated; the chapter's standing assumption $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}=1$ → hypotheses `0 ≤ ε` and `ε < 1`; reason: standing assumption of Section 5.2.1 (p. 73): the ε-ball, and so every smooth entropy, is defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$ (Definition 5.1); the hypothesis only excludes cases where the source's quantity is undefined
--   - encoding: an embedding from $\mathcal H_A$ to $\mathcal H_{A'}$ (some larger Hilbert space) → an existentially chosen finite index type `a'` and a matrix `V : Matrix a' a ℂ` with `Vᴴ * V = 1`; embedded state `(V ⊗ₖ 1) ρ (V ⊗ₖ 1)ᴴ`; reason: Lean convention; all Hilbert spaces are finite-dimensional (p. 34) and an embedding is an isometry (p. 32)
--   - encoding: max / min over the compact $\varepsilon$-ball → real `sSup` / `sInf` of the image of the ball; reason: the ball is nonempty (it contains the state) and compact and the entropies are continuous and bounded on it under the stated hypotheses (Property i, p. 73), so the supremum and infimum are the attained maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces and operators on them; CPMs → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order), operator inequality $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`; a CPM as a finite Kraus family $E[X]=\sum_k E_kXE_k^\dagger$; reason: Lean convention; every CPM between finite-dimensional spaces has a Kraus representation (Lemma 2.3, p. 33) and conversely; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma 5.2, p. 75

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Lemma 5.2**, arXiv:1203.2142v2, p. 75. Let `ρ ∈ S=(H_AB)` and `0 ≤ ε < 1 = √tr ρ`
(standing assumption of Section 5.2.1, p. 73). Then there exist an embedding `V : H_A → H_{A′}`
and a normalized state `ρ̂_{A′B} ∈ B^ε(ρ_{A′B})`, where `ρ_{A′B} = (V ⊗ 1) ρ_AB (V ⊗ 1)†`, with
`H_min(A′|B)_ρ̂ = H^ε_min(A|B)_ρ`. Moreover, there exist embeddings `U : H_A → H_{A′}` and
`W : H_B → H_{B′}` and a normalized state `ρ̂_{A′B′} ∈ B^ε(ρ_{A′B′})`, where
`ρ_{A′B′} = (U ⊗ W) ρ_AB (U ⊗ W)†`, with `H_max(A′|B′)_ρ̂ = H^ε_max(A|B)_ρ`. -/
theorem lemma_5_2 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (ρ : Matrix (a × b) (a × b) ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) :
    (∃ (a' : Type) (_ : Fintype a') (_ : DecidableEq a') (V : Matrix a' a ℂ)
        (ρhat : Matrix (a' × b) (a' × b) ℂ),
        TomamichelThesis.MinMax.IsIsometry V ∧ TomamichelThesis.PurDist.IsNormalized ρhat ∧
        ρhat ∈ epsBall ε (conjBy (V ⊗ₖ (1 : Matrix b b ℂ)) ρ) ∧
        TomamichelThesis.MinMax.Hmin ρhat = smoothHmin ε ρ) ∧
    (∃ (a' b' : Type) (_ : Fintype a') (_ : DecidableEq a') (_ : Fintype b')
        (_ : DecidableEq b') (U : Matrix a' a ℂ) (W : Matrix b' b ℂ)
        (ρhat : Matrix (a' × b') (a' × b') ℂ),
        TomamichelThesis.MinMax.IsIsometry U ∧ TomamichelThesis.MinMax.IsIsometry W ∧ TomamichelThesis.PurDist.IsNormalized ρhat ∧
        ρhat ∈ epsBall ε (conjBy (U ⊗ₖ W) ρ) ∧
        TomamichelThesis.MinMax.Hmax ρhat = smoothHmax ε ρ) := by sorry

end TomamichelThesis.Smooth
