-- Prove2me | Theorems.hex_df.hex_4e.Thm_FrontierF133_pellLucasH_pair_odd
-- name    : FrontierF133.pellLucasH_pair_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:17.577656+00:00
-- url     : https://prove2.me/theorems/df4e77f8-c424-559e-9b99-14b10e4093c4
-- title:
--   Pell Lucas H pair odd: 14. Half Pell-Lucas parity invariance: H_m is odd for all m
-- statement:
--   14. Half Pell-Lucas parity invariance: H_m is odd for all m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.pellLucasH_pair_odd` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L160-L167

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.pellLucasH_pair_odd (m : Nat) :
    pellLucasH m % 2 = 1 ∧ pellLucasH (m + 1) % 2 = 1 := by sorry
