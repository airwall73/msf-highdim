from pathlib import Path
import re, sys
root=Path(__file__).resolve().parent
scan=re.compile(r'\s+|"(?:\\.|[^"\\])*"|[a-zA-Z$][\w$`]*|[\[\]\{\},]|[^,{}\[\]\s]+',re.S)
rep={'\\[IndentingNewLine]':'\n','\\[InvisibleSpace]':' ','\\[InvisibleTimes]':'*','\\[Times]':'*','\\[LeftDoubleBracket]':'[[','\\[RightDoubleBracket]':']]','\\[LessEqual]':'<=','\\[GreaterEqual]':'>=','\\[NotEqual]':'!=','\\[Rule]':'->','\\[Equal]':'==','\\[Pi]':'Pi','\\[Infinity]':'Infinity','\\[Gamma]':'Gamma','\\[Minus]':'-','\\[InvisibleApplication]':'','\\[Contains]':'Contains'}
def convert(fn,args):
    if fn=='RowBox': return ''.join(args[0])
    if fn=='FractionBox': return '(('+args[0]+')/('+args[1]+'))'
    if fn in ('SuperscriptBox',): return '(('+args[0]+')^('+args[1]+'))'
    if fn=='SqrtBox': return 'Sqrt['+args[0]+']'
    if fn in ('InterpretationBox','StyleBox','FormBox','TagBox','ButtonBox','TooltipBox'):return args[0]
    return 'Bogus'+fn+'['+','.join(x for x in args if isinstance(x,str))+']'

def expression(tokens):
    p=0
    def parse():
        nonlocal p
        a=tokens[p]; p+=1
        if a=='{': return args('}')
        if a.startswith('"'):
            s=a[1:-1].replace('\\\n','').replace('\\"','"').replace('\\<','').replace('\\>','')
            return rep.get(s,s).replace(r'\n','\n')
        if p<len(tokens) and tokens[p]=='[':
            p+=1; return convert(a,args(']'))
        return a
    def args(end):
        nonlocal p
        out=[]
        while tokens[p]!=end:
            out.append(parse())
            if tokens[p].startswith('->'):
                p+=1
                if tokens[p] not in (',',end): parse()
            if tokens[p]==',':p+=1
            else:break
        assert tokens[p]==end, (tokens[p-4:p+3],end)
        p+=1
        return out
    return parse()

def rm_comments(code):
    s=re.compile(r'\(\*|\*\)'); d=0;p=0;v=[]
    for m in s.finditer(code):
        if m.group()=='(*':
            if d==0:v.append(code[p:m.start()]);
            d+=1
        else:
            d-=1
            if d==0:p=m.end()
    return ''.join(v)+code[p:]

for name in ['SRW','General','Percolation']:
    raw=(root/(name+'.nb')).read_text().replace('\r','').replace('\\\n',''); out=[]
    close_to_open={}; stack=[]
    for match in re.finditer(r'"(?:\\.|[^"\\])*"|\[|\]', raw,re.S):
        if match[0]=='[':stack.append(match.start())
        elif match[0]==']' and stack: close_to_open[match.start()]=stack.pop()
    for stop in re.finditer(r'\],\s*"Input"',raw):
        idx=close_to_open.get(stop.start(),0)
        if raw[idx-7:idx]!='BoxData': continue
        a=idx+1; chunk=raw[a:stop.start()]; tokens=[t for t in scan.findall(chunk) if not t.isspace()]
        try: result=expression(tokens)
        except Exception as e: print(name,'failed',a,str(e)[:200]);continue
        if not isinstance(result,str): result="\n".join(result)
        result=rm_comments(result).strip(' ;\n')
        if not result: continue
        out.append(result+';')
    (root/(name+'.wl')).write_text('\n\n'.join(f'(*cell {i}*)\n{v}' for i,v in enumerate(out)))
    print(name,len(out))
