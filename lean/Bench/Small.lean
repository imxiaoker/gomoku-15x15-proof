import Pilot.Checker
import Bench.Embed

namespace Bench
set_option Elab.async false

-- 小证书用运行测试复核，保持与主定理隔离。
def data0001 : ByteArray := gkpc% "../fixtures/0001.gkpc"
#time #eval timedCheck "0001" (fun _ => Pilot.check data0001)

def data0002 : ByteArray := gkpc% "../fixtures/0002.gkpc"
#time #eval timedCheck "0002" (fun _ => Pilot.check data0002)

def data0006 : ByteArray := gkpc% "../fixtures/0006.gkpc"
#time #eval timedCheck "0006" (fun _ => Pilot.check data0006)

def data0018 : ByteArray := gkpc% "../fixtures/0018.gkpc"
#time #eval timedCheck "0018" (fun _ => Pilot.check data0018)

def data0026 : ByteArray := gkpc% "../fixtures/0026.gkpc"
#time #eval timedCheck "0026" (fun _ => Pilot.check data0026)

def data0027 : ByteArray := gkpc% "../fixtures/0027.gkpc"
#time #eval timedCheck "0027" (fun _ => Pilot.check data0027)

def data0053 : ByteArray := gkpc% "../fixtures/0053.gkpc"
#time #eval timedCheck "0053" (fun _ => Pilot.check data0053)

def data0071 : ByteArray := gkpc% "../fixtures/0071.gkpc"
#time #eval timedCheck "0071" (fun _ => Pilot.check data0071)

def data0078 : ByteArray := gkpc% "../fixtures/0078.gkpc"
#time #eval timedCheck "0078" (fun _ => Pilot.check data0078)

def data0909 : ByteArray := gkpc% "../fixtures/0909.gkpc"
#time #eval timedCheck "0909" (fun _ => Pilot.check data0909)

def data0912 : ByteArray := gkpc% "../fixtures/0912.gkpc"
#time #eval timedCheck "0912" (fun _ => Pilot.check data0912)

def data0914 : ByteArray := gkpc% "../fixtures/0914.gkpc"
#time #eval timedCheck "0914" (fun _ => Pilot.check data0914)

def data1039 : ByteArray := gkpc% "../fixtures/1039.gkpc"
#time #eval timedCheck "1039" (fun _ => Pilot.check data1039)

def data1044 : ByteArray := gkpc% "../fixtures/1044.gkpc"
#time #eval timedCheck "1044" (fun _ => Pilot.check data1044)

def data1046 : ByteArray := gkpc% "../fixtures/1046.gkpc"
#time #eval timedCheck "1046" (fun _ => Pilot.check data1046)

def data1050 : ByteArray := gkpc% "../fixtures/1050.gkpc"
#time #eval timedCheck "1050" (fun _ => Pilot.check data1050)

-- 拒绝样例，覆盖错误输入和不成立的策略。
def rejected : List ByteArray := [
  gkpc% "../fixtures/0009.gkpc",
  gkpc% "../fixtures/0015.gkpc",
  gkpc% "../fixtures/0037.gkpc",
  gkpc% "../fixtures/0039.gkpc",
  gkpc% "../fixtures/0063.gkpc",
  gkpc% "../fixtures/0065.gkpc",
  gkpc% "../fixtures/0074.gkpc",
  gkpc% "../fixtures/0075.gkpc",
  gkpc% "../fixtures/0076.gkpc",
  gkpc% "../fixtures/0077.gkpc",
  gkpc% "../fixtures/0079.gkpc",
  gkpc% "../fixtures/0080.gkpc",
  gkpc% "../fixtures/0081.gkpc"]
#eval show IO Unit from do
  unless rejected.length == 13 && rejected.all (fun b => !Pilot.check b) do
    throw (IO.userError "pilot rejection test failed")
  IO.println "13 rejected"
end Bench
