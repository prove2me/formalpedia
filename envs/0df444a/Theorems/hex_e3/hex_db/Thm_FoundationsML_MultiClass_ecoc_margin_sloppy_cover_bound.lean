-- Prove2me | Theorems.hex_e3.hex_db.Thm_FoundationsML_MultiClass_ecoc_margin_sloppy_cover_bound
-- name    : FoundationsML.MultiClass.ecoc_margin_sloppy_cover_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:42.629774+00:00
-- url     : https://prove2.me/theorems/e3db7f11-680a-5388-9b08-14c422c8054d
-- title:
--   Sloppy cover of the margin class: $\mathcal N(\mathcal F,2\varepsilon,2\ell e^{-N\varepsilon^2/2},m)\le (e\ell m/d)^{dN}\lceil\ln\ell/2\varepsilon^2\rceil$
-- statement:
--   This is the sloppy-cover bound in the proof of Theorem 3 of Allwein, Schapire and Singer (2000), p. 130:
--   $$\mathcal N\big(\mathcal F,2\varepsilon,2\ell e^{-N\varepsilon^2/2},m\big)\le|\hat{\mathcal F}_{N,\varepsilon}|\le\Big(\frac{e\ell m}{d}\Big)^{dN}\Big\lceil\frac{\ln\ell}{2\varepsilon^2}\Big\rceil.$$
--   It states that the class of margin functions $\mathcal F=\{M_{f,\eta}: f\in\mathrm{co}(\mathcal H),\ \eta>0\}$ admits, on any sample, a small finite sloppy cover.
--
--   **Setting.**
--   1. $\mathcal H$ is a class of base classifiers $X\times\{1,\dots,\ell\}\to\{-1,+1\}$ with VC-dimension $d\ge1$, where $\ell\ge2$ and $d\le m\ell$.
--   2. $M:\mathcal Y\times\{1,\dots,\ell\}\to[-1,1]$ is a coding matrix over a finite label set with at least two labels.
--   3. $(x_1,y_1),\dots,(x_m,y_m)$ is a fixed sample, $\varepsilon>0$ and $N\ge1$.
--
--   Votes and margins are
--   $$\nu(f,\eta,x,r)=-\tfrac1\eta\ln\big(\tfrac1\ell\sum_se^{-\eta M(r,s)f(x,s)}\big),\qquad M_{f,\eta}(x,y)=\tfrac12\big(\nu(f,\eta,x,y)-\max_{r\ne y}\nu(f,\eta,x,r)\big).$$
--
--   **Statement.** There is a finite set $C$ of pairs $(g,i)$, where $g=(\hat h_1,\dots,\hat h_N)$ is a sequence of $N$ classifiers and $i$ is a scale index, such that:
--   1. $|C|\le(e\,m\ell/d)^{dN}\lceil\ln\ell/(2\varepsilon^2)\rceil$;
--   2. for every convex combination $f=\sum_j\alpha_jh_j$ of finitely many $h_j\in\mathcal H$ and every $\eta>0$, some $(g,i)\in C$ satisfies
--   $$\Pr_{(x,y)\sim S}\Big[\big|M_{f,\eta}(x,y)-M_{\bar g,\hat\eta_i}(x,y)\big|>2\varepsilon\Big]\le2\ell e^{-N\varepsilon^2/2},$$
--   where $\bar g=\frac1N\sum_k\hat h_k\in C_N$ and $\hat\eta_i=\ln\ell/(i\varepsilon)\in\mathcal E_\varepsilon$.
--
--   Combined with the uniform convergence result for sloppy covers of Schapire et al. (1998), Eq. (19) of the paper, this cover bound yields the margin-based generalization bound of Theorem 3.
--
--   **Formalization Note.** Base classifiers are Boolean-valued, with `true` read as $+1$. The cover is a `Finset` of pairs, the convex combination is indexed by an arbitrary finite type `J`, and the empirical probability is a cardinality divided by $m$.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, proof of Theorem 3, pp. 129-131 ('We have thus shown that hat F_{N,eps} is a 2 l e^{-N eps^2/2}-sloppy 2eps-cover of F. In other words, N(F, 2eps, 2 l e^{-N eps^2/2}, m) <= |hat F_{N,eps}| <= (e l m/d)^{dN} ln l/(2 eps^2)')

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

open FoundationsML.RademacherVC

namespace FoundationsML.MultiClass

theorem ecoc_margin_sloppy_cover_bound {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m ℓ N d : ℕ}
    (hℓ : 2 ≤ ℓ) (hN : 0 < N) (hd : 0 < d) (hdm : d ≤ m * ℓ)
    (H : Set (X × Fin ℓ → Bool)) (hH : HasVCDim H d)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1) (x : Fin m → X) (y : Fin m → Y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Finset ((Fin N → (X × Fin ℓ → Bool)) × ℕ),
      (C.card : ℝ) ≤ (Real.exp 1 * (m * ℓ : ℕ) / d) ^ (d * N) * ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ ∧
      ∀ (J : Type) [Fintype J] (α : J → ℝ), (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
      ∀ hJ : J → (X × Fin ℓ → Bool), (∀ j, hJ j ∈ H) → ∀ η : ℝ, 0 < η →
      ∃ p ∈ C,
        ((Finset.univ.filter fun i : Fin m => 2 * ε <
          |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M (y i) s *
                ∑ j, α j * (if hJ j (x i, s) then (1 : ℝ) else -1)))))) -
              (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
                (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s *
                  ∑ j, α j * (if hJ j (x i, s) then (1 : ℝ) else -1))))))) -
            (1 / 2) * ((-(1 / (Real.log ℓ / (p.2 * ε))) * Real.log ((1 / (ℓ : ℝ)) *
                ∑ s, Real.exp (-((Real.log ℓ / (p.2 * ε)) * (M (y i) s * ((1 / (N : ℝ)) *
                  ∑ k, (if p.1 k (x i, s) then (1 : ℝ) else -1))))))) -
              (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
                (fun r => -(1 / (Real.log ℓ / (p.2 * ε))) * Real.log ((1 / (ℓ : ℝ)) *
                  ∑ s, Real.exp (-((Real.log ℓ / (p.2 * ε)) * (M r s * ((1 / (N : ℝ)) *
                    ∑ k, (if p.1 k (x i, s) then (1 : ℝ) else -1))))))))|).card : ℝ) / m ≤
          2 * ℓ * Real.exp (-(N * ε ^ 2 / 2)) := by sorry

end FoundationsML.MultiClass
