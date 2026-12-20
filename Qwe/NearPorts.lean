import Qwe.NearReplay
/-! Five marked steps in exact closed walks on the projection.
The fifth supplies the change of orientation. -/
namespace Qwe.Rauzy.Near
variable {d : Expansion}

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem port02 (valid : Valid (expandState d seed)) : Rapid (expandState d seed) 0 false 2 false :=
  Replay.checked (v := [false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true])
    (b := false) (w := [true,false,true,false,true]) valid (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem port03 (valid : Valid (expandState d seed)) : Rapid (expandState d seed) 0 false 3 false :=
  Replay.checked (v := [true,true,false,true,false,true,false,true,false,true,true,false,true])
    (b := false) (w := [true,false,true,false,true,true,false,true,false,true,false,true,false]) valid (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem port20 (valid : Valid (expandState d seed)) : Rapid (expandState d seed) 2 false 0 false :=
  Replay.checked (v := [false,false,true,false,true,false,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false])
    (b := true) (w := [false,true,false]) valid (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem port30 (valid : Valid (expandState d seed)) : Rapid (expandState d seed) 3 false 0 false :=
  Replay.checked (v := [true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false])
    (b := true) (w := [true,false,true,false,true,false,true,false]) valid (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem port04 (valid : Valid (expandState d seed)) : Rapid (expandState d seed) 0 false 4 true :=
  Replay.checked (v := [false,false,true,false,true,false,true,false,false,true,false,true,false,true,true])
    (b := false) (w := [true,false,true,false,false,true,false,true,false,true,false]) valid (by decide +kernel)
end Qwe.Rauzy.Near
