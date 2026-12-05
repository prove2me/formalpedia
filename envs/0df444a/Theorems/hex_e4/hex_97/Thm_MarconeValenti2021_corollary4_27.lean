-- Prove2me | Theorems.hex_e4.hex_97.Thm_MarconeValenti2021_corollary4_27
-- name    : MarconeValenti2021.corollary4_27
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T16:18:45.133896+00:00
-- url     : https://prove2.me/theorems/e497c4a5-888e-5086-9d11-d417c1b9bfb4
-- title:
--   GOAL (known): Corollary 4.27 - TC*N^N <_W FindHS_Sigma01, the first multivalued function strictly stronger than every previously studied ATR0-analogue
-- statement:
--   # Corollary 4.27 — TC$\star_{\mathbb{N}^\mathbb{N}} <_W$ FindHS$_{\Sigma^0_1}$ (GOAL)
--
--   **Item**: `MarconeValenti2021.corollary4_27` — *stub (the mission's GOAL)*.
--
--   ## Paper statement (verbatim)
--
--   > "Corollary 4.27. TC$\star_{\mathbb{N}^\mathbb{N}} <_W$ FindHS$_{\Sigma^0_1}$.
--   > Proof. The reduction follows from TC$_{\mathbb{N}^\mathbb{N}} \leq_W$
--   > FindHS$_{\Sigma^0_1}$ (Proposition 4.26) and the fact that FindHS$_{\Sigma^0_1}$ is
--   > closed under product (Proposition 4.24). The fact the reduction is strict follows
--   > from the fact that FindHS$_{\Sigma^0_1}$ computes $\chi_{\Pi^1_1}$ (Proposition 4.26),
--   > while TC$\star_{\mathbb{N}^\mathbb{N}}$ does not ([18, Cor. 8.6])."
--
--   > "This shows that FindHS$_{\Sigma^0_1}$ is properly stronger than any multivalued
--   > function arising from statements related to ATR$_0$ studied so far."
--
--   ## Formal statement
--
--   ```lean
--   WStrict (Star tcNN tcNN) findHSInProb
--   ```
--
--   where `Star tcNN tcNN` models TC$\star_{\mathbb{N}^\mathbb{N}}$ (the compositional
--   product of TC$_{\mathbb{N}^\mathbb{N}}$ with itself) and `WStrict f g` is the paper's
--   $f <_W g$.
--
--   ## Status
--
--   Stub (`sorry`).  Both the reduction (Propositions 4.24 and 4.26) and the strictness
--   (separation via $\chi_{\Pi^1_1}$, [Kihara–Marcone–Pauly, Cor. 8.6]) live in the
--   represented-space/realizer layer, declared opaque in `marcone_valenti_core`.
-- source:
--   Marcone & Valenti 2021, Corollary 4.27: "TC*_NN <_W FindHS_Sigma01. The reduction follows from TC_NN <=_W FindHS_Sigma01 (Proposition 4.26) and the fact that FindHS_Sigma01 is closed under product (Proposition 4.24). The fact the reduction is strict follows from the fact that FindHS_Sigma01 computes chi_Pi11 (Proposition 4.26), while TC*_NN does not ([18, Cor. 8.6])."

import Definitions.hex_ea.hex_bf.Def_marcone_valenti_core

namespace MarconeValenti2021

/-- **Corollary 4.27** of Marcone-Valenti 2021 — the headline corollary of §4.

Paper: "Corollary 4.27. TC⋆_ℕ^ℕ <_W FindHS_Σ⁰₁.  Proof. The reduction follows
from TC_ℕ^ℕ ≤_W FindHS_Σ⁰₁ (Proposition 4.26) and the fact that FindHS_Σ⁰₁ is
closed under product (Proposition 4.24).  The fact the reduction is strict
follows from the fact that FindHS_Σ⁰₁ computes χ_Π¹₁ (Proposition 4.26), while
TC⋆_ℕ^ℕ does not ([18, Cor. 8.6])."

"This shows that FindHS_Σ⁰₁ is properly stronger than any multivalued function
arising from statements related to ATR₀ studied so far."

Here `TC⋆_ℕ^ℕ` is modeled as the compositional product `Star tcNN tcNN` of
`TC_ℕ^ℕ` with itself, and the strict Weihrauch reduction `<_W` as `WStrict`.
Both the reduction (via Propositions 4.24 and 4.26) and the strictness (via the
χ_Π¹₁ separation of [18, Cor. 8.6]) rely on the represented-space/realizer
machinery left opaque in the definition bundle, so the corollary is left as a
stub. -/
theorem corollary4_27 : WStrict (Star tcNN tcNN) findHSInProb := by
  sorry

end MarconeValenti2021
