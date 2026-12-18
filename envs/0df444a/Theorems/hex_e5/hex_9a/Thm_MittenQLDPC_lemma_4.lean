-- Prove2me | Theorems.hex_e5.hex_9a.Thm_MittenQLDPC_lemma_4
-- name    : MittenQLDPC.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:49.691839+00:00
-- url     : https://prove2.me/theorems/e59aee48-f002-5979-8711-4f64d91af3c1
-- title:
--   Lemma 4 — restriction bounds $d_X(\mathrm{Merge}_I)\ge\min(d_{\rm rep},d_B)$, $d_Z(\mathrm{Merge}_{II})\ge\min(d_{\rm rep},d_Z(\mathrm{LP}(A,B)))$
-- statement:
--   For a mitten code $\mathrm{LP}(A,B)$ (Definition 4), every $d_{\rm rep}\ge1$ and the merged codes $\mathrm{Merge}_I=\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),[\mathrm{Rep}(d_{\rm rep})\oplus B;\eta_I])$ and $\mathrm{Merge}_{II}=\mathrm{LP}([\mathrm{Rep}(d_{\rm rep})\oplus A;\eta_{II}],B)$: $d_X(\mathrm{Merge}_I)\ge\min(d_{\rm rep},d_B)$ and $d_Z(\mathrm{Merge}_{II})\ge\min(d_{\rm rep},d_Z(\mathrm{LP}(A,B)))$ (E13), $d_B=d(R(B))$.
--
--   Differences from the source:
--   - encoding: a mitten code (Definition 4) → IsMittenCode a₀ a₁ b₀ b₁: canonical form (1) with pairwise distinct group elements in each entry (check weight 9), L(a₁) and R(b₁) invertible, G non-abelian; code LP(row2 a₀ a₁, row2 b₀ b₁); reason: this is Definition 4; the 20% rate is a consequence of the full-rank condition (Theorems 1, 4), not an extra hypothesis
--   - reading: η_I, η_II have e "in the two columns corresponding to the marked information bits" (p. 53, Figure 6) → η has e at the first column of Rep(d_rep) and at the first column of the 1×2 factor (b₀ resp. a₀, the free column carrying the canonical logicals of Theorem 1), 0 elsewhere; reason: Figure 6 hatches the a₀/b₀ bit and the Rep bit where the logical indicator sits; the canonical X̄ (resp. Z̄) logicals live on these columns (Theorem 1, proof of Lemma 5); for Rep(d) the first and the last column are exchanged by the reversal symmetry of Rep(d), so either choice gives an equivalent code
--   - encoding: Rep(d_rep), d_rep a positive integer (the paper uses odd d_rep ≥ 3 but no statement restricts it) → d : ℕ with 1 ≤ d; Rep(1) is the empty 0×1 check matrix; reason: Rep(d) is undefined at d = 0; every d_rep the paper allows is covered
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Lemma 4, p. 54

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 4** (Bounds from restriction to the component codes, arXiv:2607.28795v2, p. 54). For a
mitten code `LP(A, B)` (Definition 4), `A = [a₀ a₁]`, `B = [b₀ b₁]`, every `d_rep ≥ 1` and the merged
codes `Merge_I = LP(Rep(d_rep), [Rep(d_rep) ⊕ B ; η_I])`,
`Merge_II = LP([Rep(d_rep) ⊕ A ; η_II], B)` of Appendix E.2:
`d_X(Merge_I) ≥ min(d_rep, d_B)` and `d_Z(Merge_II) ≥ min(d_rep, d_Z(LP(A, B)))` (E13), with
`d_B = d(R(B))`. -/
theorem lemma_4 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (hM : IsMittenCode a₀ a₁ b₀ b₁) (d : ℕ) (hd : 1 ≤ d) :
    min (d : ℕ∞) (dR (row2 b₀ b₁)) ≤ lpDX (repMat d) (mergeFactor d (row2 b₀ b₁)) ∧
    min (d : ℕ∞) (lpDZ (row2 a₀ a₁) (row2 b₀ b₁)) ≤
      lpDZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁) := by sorry

end MittenQLDPC
