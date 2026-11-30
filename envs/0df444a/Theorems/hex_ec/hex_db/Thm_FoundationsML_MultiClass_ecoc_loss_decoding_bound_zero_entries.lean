-- Prove2me | Theorems.hex_ec.hex_db.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_bound_zero_entries
-- name    : FoundationsML.MultiClass.ecoc_loss_decoding_bound_zero_entries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:21:40.469154+00:00
-- url     : https://prove2.me/theorems/ecdb8c8d-33ba-58cc-b768-61d67bb1a66d
-- title:
--   ECOC loss-based decoding bound with zero entries: $\frac c\rho(q+(1-q)\bar\varepsilon/L(0))$
-- statement:
--   This makes explicit how zero entries of the coding matrix enter the ECOC loss-based decoding bound.
--
--   Let $M\in\{-1,0,+1\}^{\mathcal Y\times c}$ be a coding matrix with $c\ge1$ columns, and $\rho>0$ a lower bound on the distance $\Delta(M(r),M(r'))=\sum_s\frac{1-M(r,s)M(r',s)}2$ between distinct rows. Let $L\ge0$ be a loss with $L(z)+L(-z)\ge2L(0)>0$, $f_1,\dots,f_c$ real-valued hypotheses, $h$ a loss-based decoder, and $(x_1,y_1),\dots,(x_m,y_m)$ a sample with $m\ge1$. Let
--   $$
--   T=\{(i,s):M(y_i,s)=0\}
--   $$
--   be the set of example–column pairs ignored during training, and $q=|T|/(mc)$ the fraction of ignored pairs. Then
--   $$
--   \frac1m\bigl|\{i:h(x_i)\neq y_i\}\bigr|\le\frac c\rho\Bigl(q+\frac1{mc}\sum_{(i,s)\notin T}\frac{L(M(y_i,s)f_s(x_i))}{L(0)}\Bigr)=\frac c\rho\Bigl(q+(1-q)\frac{\bar\varepsilon_{T^c}}{L(0)}\Bigr),
--   $$
--   where $\bar\varepsilon_{T^c}$ is the average binary loss restricted to the non-ignored pairs.
--
--   This is the rewriting of the loss-based decoding bound given by Allwein, Schapire and Singer. It exhibits the trade-off in designing the code: rows should be far apart (large $\rho$) and have few zeros (small $q$), but both requirements may make the induced binary problems harder (large restricted loss).
--
--   **Formalization Note** The indicator of $T$ and the restricted sum are written with `if M (y i) s = 0 then … else …` inside double sums over $i$ and $s$.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, discussion after Corollary 2 (rewriting of the bound of Theorem 1 with q and the restricted average loss), p. 124; cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_loss_decoding_bound_zero_entries {X Y : Type*} [DecidableEq Y] {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z)) (hLpos : 0 < L 0)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, L (M (h x) s * f s x) ≤ ∑ s, L (M l s * f s x))
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      ((c : ℝ) / ρ) * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (1 : ℝ) else 0) +
        (1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (0 : ℝ) else L (M (y i) s * f s (x i)) / L 0)) := by sorry

end FoundationsML.MultiClass
