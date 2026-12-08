-- Prove2me | Theorems.hex_fc.hex_eb.Thm_SwapSchur_main_result_qpa
-- name    : SwapSchur.main_result_qpa
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:20.78948+00:00
-- url     : https://prove2.me/theorems/fceb4085-fd77-579f-afc7-c1067ce5eee8
-- title:
--   Main result (Sec. VII A): |η_λ⟩ is the Young-Yamanouchi vector of the column-ordered tableau and E_QPA = Tr_discard ∘ E_Schur
-- statement:
--   For every $\lambda\vdash n$ with at most $d$ rows:
--
--   1. $|\phi_\lambda\rangle$ is a joint eigenvector of the Jucys-Murphy elements: $X_j|\phi_\lambda\rangle=c_\lambda(j)|\phi_\lambda\rangle$ for every position $j$, with $X_j=\sum_{i<j}P_{(i\,j)}$ and $c_\lambda(j)$ the content (column $-$ row) of the box of the column-ordered tableau $T^\diamond_\lambda$ holding $j$;
--   2. $|\eta_\lambda\rangle$ coincides up to a phase with the Young-Yamanouchi vector $|v_\lambda\rangle$ of $T^\diamond_\lambda$: $\mathrm{span}\{U^{\otimes n}|\phi_\lambda\rangle:U\in SU(d)\}$ ($=Q^d_\lambda\otimes\mathrm{span}\{|\eta_\lambda\rangle\}$) equals the Young-Yamanouchi subspace ($=Q^d_\lambda\otimes\mathrm{span}\{|v_\lambda\rangle\}$);
--   3. for every $n\ge1$ and every operator $\sigma$ on $n$ qudits, $\mathrm{Tr}_{\text{all but qudit }n}\,\mathrm{Tr}_{\rm reg}\,\mathcal E_{\rm Schur}(\sigma)=\mathcal E_{\rm QPA}(\sigma)$ (Eq. (107)).
--
--   Differences from the source:
--   - reading: "the Young-Yamanouchi basis vector indexed by the column-ordered tableau T⋄_λ" → the joint eigenvectors in the λ-isotypic component of the Jucys-Murphy elements with the contents of T⋄_λ (Okounkov-Vershik); |η_λ⟩ ∝ |v_λ⟩ stated as span{U^{⊗n}ϕ_λ} = that subspace, and clause 1 as the eigen-equation for ϕ_λ; reason: basis-free, no Schur transform or basis of P_λ is chosen; the contents of a standard tableau determine its Young-Yamanouchi vector up to phase
--   - reading: "the optimal single-output QPA channel" of Ref. [8] → E_QPA(σ) = Tr_{all but qudit n}(Σ_λ m(n,λ) Y_λ Π_λ T(σ) Π_λ Y_λ), Y_λ the projector onto the Young-Yamanouchi subspace; optimality is not stated; reason: the paper describes [8]'s protocol as weak Schur sampling, correction to the Young-Yamanouchi state of T⋄_λ and retaining qudit n; optimality is the theorem of Ref. [8], not of this paper
--   - encoding: the QPA input ρ^{⊗n} → every operator σ, with the twirl T(σ) in both channels; reason: for permutation-invariant inputs T(σ) = σ; both sides are linear
--   - encoding: qudit n, "the bottom box of the rightmost column" → position n − 1 (0-based); the column layout puts the last box of the last column there; reason: Lean convention
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Main result (Sec. VII A, Eq. (107)), p. 18

import Mathlib
import Definitions.hex_a9.hex_24.Def_SwapSchur_Channels

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Main result** (Sec. VII A, Eq. (107)), arXiv:2610.02103v1, p. 18. For every `λ ⊢ n` (at most
`d` rows):
(i) `|ϕ_λ⟩` is a joint eigenvector of the Jucys-Murphy elements `X_j = Σ_{i<j} P_{(i j)}` with
eigenvalue the content of the box of `T⋄_λ` holding `j` (column-ordered tableau);
(ii) `|η_λ⟩` coincides up to a phase with the Young-Yamanouchi basis vector `|v_λ⟩` indexed by
`T⋄_λ`: `span{U^{⊗n}|ϕ_λ⟩ : U ∈ SU(d)}` (`= Q^d_λ ⊗ span{|η_λ⟩}`) is the Young-Yamanouchi subspace
(`= Q^d_λ ⊗ span{|v_λ⟩}`);
(iii) the single-output QPA channel of Ref. [8] is the USS channel followed by the trace-out,
`E_QPA = Tr_discard ∘ E_Schur`, where `Tr_discard` traces out the Schur-label register and every
qudit except qudit `n`. -/
theorem main_result_qpa :
    (∀ n d : ℕ, ∀ lam : Partition d n, ∀ j : Fin n,
      jucysMurphy d j *ᵥ repState n d lam.val =
        ((content lam.val j.val : ℤ) : ℂ) • repState n d lam.val) ∧
    (∀ n d : ℕ, ∀ lam : Partition d n,
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
          (WithLp.toLp 2 (tensorPow (ι := Fin n) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
            repState n d lam.val) : EuclideanSpace ℂ (Cfg n d))) =
        yySubspace lam) ∧
    (∀ n d : ℕ, ∀ hn : 0 < n, ∀ σ : Op n d,
      ptraceKeep {⟨n - 1, by omega⟩} (applyQ (eSchur n d) σ) = eQPA hn σ) := by sorry

end SwapSchur
