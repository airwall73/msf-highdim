from pathlib import Path
from mathics.core.parser import parse, MathicsSingleLineFeeder
from mathics.core.definitions import Definitions
from mathics.core.atoms import Integer, Real, String
from mathics.core.symbols import Symbol
import re,pickle
folder=Path(__file__).resolve().parent
def conv(o):
 if isinstance(o,Integer):return int(o.value)
 if isinstance(o,Real):return float(o.value)
 if isinstance(o,String):return str(o.value)
 if isinstance(o,Symbol):return o.name.split('`')[-1]
 return (conv(o.head),*[conv(k) for k in o.elements])
defs=Definitions(); result={}
for n in ['General','Percolation','SRW']:
 sources=re.split(r'\(\*cell \d+\*\)',(folder/(n+'.wl')).read_text())[1:]
 if n=='SRW':sources=['\n'.join(sources[32:34])]; sources[0]='\n'.join(l for l in sources[0].splitlines() if l.startswith(('nrSAW[','nrBAW[')) and 'If' in l)
 if n=='Percolation':sources=sources[:54];sources[23]=sources[26]='0;'
 for i,s in enumerate(sources):
  try: result[n,i]=conv(parse(defs, MathicsSingleLineFeeder(' '.join(s.splitlines()),'<input>')))
  except Exception as e:print(n,i,'fails',str(e)[:120]);raise
import json,gzip
raw=json.dumps([[name,i,value] for (name,i),value in result.items()],separators=(',',':')).encode()
(folder/'notebook_equations.json.gz').write_bytes(gzip.compress(raw,mtime=0))
print('parsed',len(result))
