-- Prove2me | Theorems.hex_df.hex_4e.Thm_NeutronDiffQ_observation_3
-- name    : NeutronDiffQ.observation_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:55.677611+00:00
-- url     : https://prove2.me/theorems/df4e809d-75e0-5693-85d9-6fc986fbdba5
-- title:
--   Observation 3 — products of zero embeddings: $\hat I^d_{l'\to l''}\hat I^d_{l\to l'}=\hat I^d_{l\to l''}$
-- statement:
--   For levels $1\le l<l'<l''\le L$, the zero embeddings of Definition 11 compose like the interpolation operators:
--   $$\hat I^d_{l'\to l''}\cdot\hat I^d_{l\to l'}=\hat I^d_{l\to l''}.$$
--
--   This is used to assemble block encodings of multilevel interpolation from one-level pieces.
--
--   Differences from the source:
--   - reading: the levels l, l', l'' are left implicit → 1 ≤ l < l' < l'' ≤ L; reason: the embeddings are blocks of an L × L block matrix and Definition 10 defines I^d_{l→l'} for l < l'
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Observation 3, p. 21

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Observation 3** (arXiv:2604.05098v2, p. 21; product of zero embeddings).
`Î^d_{l'→l''} · Î^d_{l→l'} = Î^d_{l→l''}` (89) for levels `1 ≤ l < l' < l'' ≤ L`. -/
theorem observation_3 (d L l l' l'' : ℕ) (hl : 1 ≤ l) (h1 : l < l') (h2 : l' < l'')
    (h3 : l'' ≤ L) :
    interpHat d L l' l'' * interpHat d L l l' = interpHat d L l l'' := by sorry

end NeutronDiffQ
