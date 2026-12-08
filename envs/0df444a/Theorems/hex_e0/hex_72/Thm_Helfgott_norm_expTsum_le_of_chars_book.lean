-- Prove2me | Theorems.hex_e0.hex_72.Thm_Helfgott_norm_expTsum_le_of_chars_book
-- name    : Helfgott.norm_expTsum_le_of_chars_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:12:32.493388+00:00
-- url     : https://prove2.me/theorems/e0725999-05dd-5ae0-ab49-03eda697e849
-- title:
--   Major-arc character-sum bound: $\|S(\alpha)\|\le D+\|M\|/\varphi(q)+\sqrt q\,(E+D)$
-- statement:
--   ## Character-sum major-arc bound (AddCircle form)
--
--   Let $q\ge1$, $c:\mathbb N\to\mathbb C$ a summable sequence, $\beta\in\mathbb R$, and $b$ a unit of $\mathbb Z/q\mathbb Z$. Put
--   $$S(\gamma)=\sum_{n\ge1}c_n\,e(n\gamma),\qquad S_\chi(\gamma)=\sum_{n\ge1}c_n\,\chi(n)\,e(n\gamma).$$
--   Suppose:
--   - **Non-coprime part:** $\sum_n\|c_n-c_n^{(\mathrm{cop})}\|\le D$, where $c_n^{(\mathrm{cop})}=c_n$ if $(n,q)=1$ and $0$ otherwise.
--   - **Per-character bound:** for every Dirichlet character $\psi$ mod $q$,
--     $$\bigl\|S_{\bar\psi^{\mathrm{prim}}}(\beta)-[\psi=1]\,M\bigr\|\le E,$$
--     where $\bar\psi^{\mathrm{prim}}$ is the primitive character inducing $\bar\psi$, and $[\psi=1]$ is $1$ if $\psi$ is principal.
--
--   Then, writing $\gamma=(b/q+\beta)\bmod1$,
--   $$\|S(\gamma)\|\;\le\;D+\frac{\|M\|}{\varphi(q)}+\sqrt q\,(E+D).$$
--
--   **Role.** This is the standard character-expansion bound [Iwaniec–Kowalski, Prop.\,4.1, Helfgott, proof of Thm\,7.1]. The sum $S(\gamma)$ is expanded over characters via Bombieri's identity (orthogonality of characters, Gauss-sum bound $\|\tau(\chi)\|\le\sqrt q$); Parseval gives the $\varphi(q)$ denominator for the principal-character main term; the $\sqrt q\,(E+D)$ term is the root-mean-square over all $\varphi(q)$ characters.
--
--   This is the AddCircle-transported form of `TernaryGoldbach/MinorArcs/BaseGap.lean` theorem `norm_expTsum_le_of_chars`. Released as **Open**; its proof (porting the Bombieri machinery — `parseval_chars`, `sum_char_mul_S`, `norm_sq_gaussSum`, etc.\ — from `Bombieri.lean` to the AddCircle normalisation via `fourier_coe_apply`) is deferred to a child node.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap.lean` (lines 93–230); Helfgott, The Ternary Goldbach Conjecture, proof of Cor.\,7.1.3.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap.lean norm_expTsum_le_of_chars (AddCircle transport)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem norm_expTsum_le_of_chars_book {q : ℕ} [NeZero q] {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖) (β : ℝ) {b : ZMod q} (hb : IsUnit b) {M : ℂ} {E D : ℝ}
    (hD : ∑' n, ‖c n - coprimePart q c n‖ ≤ D)
    (hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖Schar ψ⁻¹.primitiveCharacter c ((β : ℝ) : AddCircle (1:ℝ)) - (if ψ = 1 then M else 0)‖ ≤ E) :
    ‖expSum c (((b.val : ℝ) / q + β : ℝ) : AddCircle (1:ℝ))‖ ≤
      D + ‖M‖ / q.totient + Real.sqrt q * (E + D) := by sorry

end Helfgott
