-- Prove2me | Theorems.hex_df.hex_55.Thm_CentralStrQ_Supplement_lemma_6_17
-- name    : CentralStrQ.Supplement.lemma_6_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:53.20977+00:00
-- url     : https://prove2.me/theorems/df5537ac-902e-5153-8e6c-4b62bdd9c73d
-- title:
--   Lemma 6.17 — $\mathrm{LCP}_{T_1}[i]=\lfloor \mathrm{LCP}_{T_2}[\Delta+i]/\delta\rfloor$ for $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)\in[0\,.\,.\,\sigma_2)^{\delta|T_1|}$ and $\Delta=|T_2|-|T_1|=(\delta-1)|T_1|$. Then for every $i\in[1\,.\,.\,|T_1|]$,
--
--   $$\mathrm{LCP}_{T_1}[i]=\left\lfloor\frac{\mathrm{LCP}_{T_2}[\Delta+i]}{\delta}\right\rfloor.$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. Here $\mathrm{LCP}_T$ is the LCP array of Definition 3.13: $\mathrm{LCP}_T[1]=0$ and $\mathrm{LCP}_T[i]=\mathrm{lcp}(T[\mathrm{SA}_T[i-1]\,.\,.\,|T|],\,T[\mathrm{SA}_T[i]\,.\,.\,|T|])$ for $i>1$.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). The floor of the quotient is natural-number division.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.17, p.66 (PDF p.67)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.17, p.66 (PDF p.67): "Let σ1, σ2 ∈ Z≥2 satisfy σ2 ≤ σ1, and let T1 ∈ [0..σ1)+. Denote δ = 2⌈logσ2 σ1⌉ + 3, T2 = extmapσ1,σ2(T1) ∈ [0..σ2)δ|T1| (Definition 4.21), and ∆ = |T2| − |T1| = (δ−1)|T1|. Then, for every i ∈ [1..|T1|], it holds LCPT1[i] = ⌊LCPT2[∆+i]/δ⌋ (see Definition 3.13)."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). `LCP` is the published LCP array (Definition 3.13, `LCP_T[1] = 0`); `⌊·/δ⌋` is natural-number division. -/
theorem lemma_6_17 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T₁.length →
      LCP T₁ i = LCP (extmap σ₁ σ₂ T₁) ((extmap σ₁ σ₂ T₁).length - T₁.length + i) / (2 * Nat.clog σ₂ σ₁ + 3) := by sorry

end CentralStrQ.Supplement
