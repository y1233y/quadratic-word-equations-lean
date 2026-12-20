import Qwe.SevenBases
import Qwe.InvColorCycles
import Qwe.InvCapacity

import Qwe.PaperDiagramCount

namespace Qwe.Rauzy.Seven
open Diagram Marked
variable {s t : State} {l r : Parity.Tag}

theorem PairOn.mu_eq (c : PairOn l r s t) : Marked.mu s = Marked.mu t := by
  obtain ⟨_,_,_,reg,d,e⟩ := c.shared
  rw [Marked.mu_eq c.first.1 c.first.2.1,Marked.mu_eq c.second.1 c.second.2.1,
    count_classes c.first d reg,count_classes c.second e reg,c.same_size]

end Qwe.Rauzy.Seven
