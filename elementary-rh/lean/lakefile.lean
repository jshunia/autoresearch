import Lake
open Lake DSL

package elementaryRH where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

require ordinaryRH from git
  "https://github.com/suquark/understanding-rh.git" @ "72c2dc697f14dfe27c7b143597ef5023dd65a527"

@[default_target]
lean_lib ElementaryRH
