import ElementaryRH.Alignment.Strict
import ElementaryRH.Identification.Riemann

namespace ElementaryRH

theorem riemann_hypothesis : RiemannHypothesis :=
  riemann_hypothesis_of_gcd log_central_gcd

end ElementaryRH
